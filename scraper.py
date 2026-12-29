#!/usr/bin/env python3
"""공모전 수집기: 위비티 + 콘테스트코리아 + 소통24 -> data/contests.json

원칙
- robots.txt를 먼저 읽고, 허용된 주소만 요청 간격을 두고 순서대로 요청한다.
- 공고 본문은 저장하지 않는다. 제목·주최·기간·상금 같은 사실 정보와 원문 링크,
  AI 사용 규정이 적힌 짧은 문구(70자 이내)만 저장한다.
- 한 사이트가 실패하면 그 사이트의 기존 데이터를 유지하고,
  모두 실패하면 기존 JSON을 건드리지 않은 채 종료 코드 1로 끝낸다.

실행: python scraper.py            (전체)
      python scraper.py --dry-run  (저장하지 않고 결과만 출력)
"""
from __future__ import annotations

import argparse
import base64
import difflib
import hashlib
import io
import json
import logging
import os
import re
import sys
import time
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from urllib.parse import parse_qs, urlencode, urljoin, urlparse
from urllib.robotparser import RobotFileParser

import requests
from bs4 import BeautifulSoup

# ───────────── 설정 ─────────────
KST = timezone(timedelta(hours=9))
OUT = Path(__file__).resolve().parent / "data" / "contests.json"
USER_AGENT = "ContestPickBot/1.0 (personal, non-commercial; once a day)"
DELAY = 2.5            # 요청 사이 간격(초). robots.txt의 Crawl-delay가 더 길면 그 값을 쓴다.
TIMEOUT = 20
RETRIES = 2
MAX_DETAILS = 90       # 사이트별 하루 상세 페이지 요청 상한. 넘친 항목은 다음 날 이어서 받는다.
KDF_ITER = 600_000     # 비밀번호 대입 공격을 느리게 만드는 반복 횟수
OCR_LIMIT = 25         # 사이트별 하루 포스터 문자 인식 상한
DETAIL_VERSION = 5     # 상세 해석 규칙을 고치면 올린다. 기존 글도 상세를 다시 받는다.
MIN_ITEMS = 3          # 이보다 적게 나오면 사이트 구조가 바뀐 것으로 보고 실패 처리

# 위비티 분야 번호: 1 기획/아이디어, 2 광고/마케팅, 10 영상, 20 웹/IT, 23 문학/글, 25 네이밍/슬로건
WEVITY_PAGES = 5
WEVITY_CATEGORIES = [25, 1, 23, 2, 10, 20]
# 콘테스트코리아: 전체 목록 + 네이밍·슬로건 분야 + 통합검색
CK_PAGES = 5
CK_NAMING = "030210001"
CK_SEARCHES = ["슬로건", "AI", "숏폼", "수기", "웹소설", "아이디어"]

# 소통24: 진행 중인 글이 앞쪽에 모여 있다
SOTONG_PAGES = 3

# 이 분야'만' 달린 글은 공모전이 아니라고 보고 뺀다.
NOT_CONTEST = {"대외활동/서포터즈", "봉사활동", "취업/창업"}

# 상세 본문에 이 단어가 있으면 단어만 keywords에 기록한다(본문은 저장하지 않음).
BODY_TERMS = {
    "슬로건": r"슬로건", "네이밍": r"네이밍|명칭\s*공모", "캐치프레이즈": r"캐치프레이즈",
    "표어": r"표어", "정책제안": r"정책\s*(제안|아이디어)", "아이디어": r"아이디어",
    "AI": r"(?<![A-Za-z])AI(?![A-Za-z])|인공지능", "생성형": r"생성형",
    "숏폼": r"숏폼|쇼츠|릴스", "이미지": r"이미지", "수기": r"수기(?!간)|체험담",
    "웹소설": r"웹\s*소설", "홍보": r"홍보", "면접": r"(대면|오프라인|현장)\s*면접|면접\s*(심사|전형|평가)",
}

log = logging.getLogger("scraper")


# ───────────── 공통 도구 ─────────────
class ParseError(RuntimeError):
    """페이지는 받았지만 기대한 구조가 아닐 때."""


def today() -> date:
    return datetime.now(KST).date()


def clean(text: str | None) -> str:
    return re.sub(r"\s+", " ", (text or "").replace("\xa0", " ")).strip()


def soup_of(content: bytes | str) -> BeautifulSoup:
    return BeautifulSoup(content, "html.parser")


def parse_won(text: str) -> int | None:
    """'1천만원', '1억 5천만 원', '200만원', '1,000,000원' -> 원 단위 정수(첫 금액)."""
    m = re.search(r"\d[\d.억만천백십]*원|\d[\d.천백십]*억", re.sub(r"[,\s]", "", text or ""))
    if not m:
        return None

    def small(part: str) -> float:                     # '2천5백' -> 2500, '5024' -> 5024
        total = 0.0
        for num, unit in re.findall(r"(\d+(?:\.\d+)?)([천백십]?)", part):
            total += float(num) * {"천": 1000, "백": 100, "십": 10, "": 1}[unit]
        return total

    rest, won = m[0].removesuffix("원"), 0.0
    for mark, unit in (("억", 100_000_000), ("만", 10_000)):
        if mark in rest:
            head, rest = rest.split(mark, 1)
            won += small(head) * unit
    return int(won + small(rest)) or None


def find_dates(text: str) -> list[date]:
    out = []
    for y, m, d in re.findall(r"(20\d\d)\s*[.\-/년]\s*(\d{1,2})\s*[.\-/월]\s*(\d{1,2})", text or ""):
        try:
            out.append(date(int(y), int(m), int(d)))
        except ValueError:
            pass
    return out


def dday_number(text: str) -> int | None:
    """'D-12' -> 12, 'D-DAY' -> 0, 마감/표시 없음 -> None"""
    m = re.search(r"D\s*-\s*(\d+|DAY)", text or "", re.I)
    if not m:
        return None
    return 0 if m[1].upper() == "DAY" else int(m[1])


def norm(text: str) -> str:
    """중복 비교용: 괄호표기·연도·법인표기·기호 제거."""
    t = re.sub(r"\(주\)|㈜|주식회사|\(재\)|\(사\)|재단법인|사단법인", "", text or "")
    t = re.sub(r"20\d\d\s*년?도?", "", t)
    return re.sub(r"[^0-9a-z가-힣]", "", t.lower())


def title_host_hash(c: dict) -> str:
    return hashlib.sha1(f"{norm(c['title'])}|{norm(c['host'])}".encode()).hexdigest()[:16]


class Fetcher:
    """robots.txt 확인 + 요청 간격 + 재시도."""

    def __init__(self, base: str):
        self.base = base
        self.s = requests.Session()
        self.s.headers.update({"User-Agent": USER_AGENT, "Accept-Language": "ko-KR,ko;q=0.9"})
        self.last = 0.0
        self.delay = DELAY
        self.robots = RobotFileParser()
        for attempt in range(RETRIES + 1):
            try:
                r = self._raw(urljoin(base, "/robots.txt"))
                break
            except requests.RequestException as e:
                if attempt == RETRIES:
                    raise
                log.warning("연결 재시도 %d/%d: %s", attempt + 1, RETRIES, type(e).__name__)
                time.sleep(15 * (attempt + 1))
        if r.status_code in (404, 410):
            self.robots.parse([])                      # robots.txt가 없으면 제한 없음
        elif r.ok:
            self.robots.parse(r.content.decode("utf-8", "replace").splitlines())
        else:                                          # 확인할 수 없으면 수집하지 않는다
            raise PermissionError(f"robots.txt 확인 실패 (HTTP {r.status_code})")
        self.delay = max(DELAY, float(self.robots.crawl_delay(USER_AGENT) or 0))

    def _raw(self, url: str) -> requests.Response:
        wait = self.last + self.delay - time.monotonic()
        if wait > 0:
            time.sleep(wait)
        try:
            return self.s.get(url, timeout=TIMEOUT)
        finally:
            self.last = time.monotonic()

    def get(self, url: str) -> bytes:
        if not self.robots.can_fetch(USER_AGENT, url):
            raise PermissionError(f"robots.txt가 허용하지 않는 주소: {url}")
        for attempt in range(RETRIES + 1):
            try:
                r = self._raw(url)
                if r.status_code in (401, 403, 429):   # 거부 의사로 보고 재시도하지 않는다
                    raise PermissionError(f"HTTP {r.status_code}: {url}")
                r.raise_for_status()
                return r.content
            except requests.RequestException as e:
                if attempt == RETRIES:
                    raise
                log.warning("재시도 %d/%d: %s", attempt + 1, RETRIES, e)
                time.sleep(3 * (attempt + 1))
        raise AssertionError("unreachable")


def new_item(**kw) -> dict:
    base = dict(
        id="", source="", title="", host="", fields=[], start=None, deadline=None,
        deadlineEstimated=True, target="", prizeText="", prizeTotal=None, prizeFirst=None,
        prizeIsCap=False, fee="", keywords=[], url="", alt=[], detailed=0,
        tasks=[], onsite=False, ocr=False,    # 본문에서 읽은 할 일 / 현장·활동형 여부 / 포스터를 읽었는지
        ai="", aiNote="", bodyLen=0,         # ai: ban(금지·제한) | ok(허용 명시) | ""(언급 없음)
    )
    base.update(kw)
    return base


def text_lines(el) -> list[str]:
    """화면에서 줄이 바뀌는 곳을 기준으로 나눈 글. AI 문구를 줄 단위로 판단하는 데 쓴다."""
    for x in el.find_all(["br", "p", "div", "li", "tr", "h1", "h2", "h3", "h4", "h5", "h6"]):
        x.insert_before("\n")
        x.append("\n") if x.name != "br" else None
    return [t for t in (clean(x) for x in re.split(r"\n", el.get_text())) if t]


AI_WORD = r"(?:(?<![A-Za-z])AI(?![A-Za-z])|인공지능|생성형|챗\s*GPT|Chat\s*GPT|미드저니)"
AI_NO = (r"(?:보조\s*(?:용도|수단|도구)?\s*(?:로|으로)만|금지|불가|제외|제한(?!\s*(?:없|이\s*없))|실격|탈락|취소|반려|불인정|무효|감점|안\s*됩|안\s*되|수\s*없|"
         r"(?:허용|인정|허가|접수|심사)(?:하지|되지|하지는|되지는)\s*않|(?:사용|활용|이용)(?:하지|되지)\s*(?:않|마|말))")
AI_YES = r"(?:(?<!불)가능|허용|무방|권장|환영|필수|자유|제한\s*(?:없|이\s*없)|수\s*있)"
# '미표기 시 실격', '저작권 침해 시 취소'처럼 조건이 붙은 문장은 AI 사용 자체를 막는 것이 아니다.
AI_IF = r"무단|(?:참여|참가|지원)\s*할?\s*수\s*없|미\s*(?:표기|기재|명시|고지|제출|표시)|(?:밝히|명시|표기|기재|고지|표시|제출|공개)하?지\s*않|침해|표절|도용|허위"


def ai_policy(lines: list[str]) -> tuple[str, str]:
    """공고문에서 AI 사용을 막거나 허용하는 문장을 찾는다. (판정, 근거 문구)"""
    verdict = ("", "")
    for line in lines:
        for part in re.split(r"(?<=[.;。])\s+|\s[■□※●○▶•·]\s", line):
            word = re.search(AI_WORD, part, re.I)
            # 'AI 또는 PSD 원본'의 AI는 일러스트레이터 파일이다.
            if word and re.search(r"PSD|EPS|전개도|일러스트레이터|벡터|\bPDF\b|파일\s*형식|원본\s*파일", part[max(0, word.start() - 25):word.end() + 25], re.I):
                word = None
            if not word:
                continue
            note = clean(part[max(0, word.start() - 15):word.start() + 55])
            near = part[max(0, word.start() - 5):word.end() + 60]
            near = re.split(r"실존|초상|타인|제3자", near)[0]   # 이 뒤의 금지는 AI가 아닌 다른 대상에 관한 것
            before = part[max(0, word.start() - 25):word.start()]
            if (re.search(AI_NO, near) or re.search(r"(?:금지|불가|제외)\s*[:(\-]", before)) and not re.search(AI_IF, near):
                return "ban", note                     # 금지 문구가 하나라도 있으면 금지로 본다
            if re.search(AI_YES, near) and not verdict[0]:
                verdict = ("ok", note)
            elif not verdict[1]:
                verdict = ("", note)                   # 언급은 있으나 판정하기 어려움: 문구만 보여준다
    return verdict


# 응모자가 실제로 만들어 내는 것. '작업 낱말 + 제출·작성 같은 행동'이 함께 있을 때만 인정한다.
TASKS = {
    "오류 찾기·제보": r"오류|불편\s*사항|개선\s*(?:사항|의견|제안)|문제점",
    "의견·아이디어": r"아이디어|제안서|정책\s*제안|의견|비법|기획서|기획안",
    "문구·이름": r"슬로건|네이밍|명칭|문구|문안|표어|캐치프레이즈|[삼사오육]행시|한\s*줄",
    "글쓰기": r"수기|에세이|수필|후기|사연|스토리|시나리오|소설|동화|원고|기고문|보고서",
    "이미지·디자인": r"디자인|로고|포스터|캐릭터|일러스트|웹툰|이모티콘|카드\s*뉴스|이미지",
    "영상": r"숏폼|영상|UCC|릴스|쇼츠",
    "음악": r"작곡|음원|노래|CM\s*송|가사",
    "퀴즈·설문": r"퀴즈|설문|투표",
    "데이터·개발": r"데이터\s*분석|웹\s*서비스|앱\s*개발|프로그램\s*개발|프로토타입|챗봇",
}
DO = r"(?:제출|작성|제작|응모|공모|접수|보내|제보|출품|업로드|창작|개발|찾아|찾기|신고|알려|남겨|참여)"
LABEL = r"(?:공모|응모|참여|모집|제출|과제)\s*(?:분야|내용|주제|방법|부문|작품|과제|물)"
ONSITE = (r"오디션|현장\s*(?:참여|참석|심사|경연|평가)|대면\s*(?:심사|평가|회의|면접|활동)|면접|발대식|오프라인\s*(?:활동|모임|참석|교육)|"
          r"정기\s*(?:회의|모임)|활동\s*기간|활동비|월\s*\d+\s*회|실물\s*(?:제출|작품)|원화|직접\s*(?:촬영|그린|방문)|경연")


def find_tasks(lines: list[str]) -> list[str]:
    out = []
    for name, word in TASKS.items():
        near = re.compile(rf"(?:{word}).{{0,30}}{DO}|{LABEL}.{{0,40}}(?:{word})", re.I)
        if name.startswith("오류"):                    # '맞춤법 오류는 수정될 수 있음' 같은 안내문을 거른다
            near = re.compile(rf"(?:{word}).{{0,20}}(?:찾|제보|신고|발견|알려|제안)")
        if any(near.search(x) for x in lines):
            out.append(name)
    return out


def analyze(lines: list[str], ocr_lines: list[str] | None = None) -> dict:
    """공고 본문(+포스터에서 읽은 글자)을 분석한다. 본문 자체는 결과에 넣지 않는다."""
    if ocr_lines:
        # 문자 인식 결과는 띄어쓰기가 들쭉날쭉하므로 붙여 쓴 줄도 함께 검사한다.
        fixed = [re.sub(r"(?<![A-Za-z])A[lI1|](?![A-Za-z])", "AI", x) for x in ocr_lines]
        lines = lines + fixed + [re.sub(r"\s", "", x) for x in fixed]
    text = clean(" ".join(lines))
    ai, note = ai_policy(lines)
    return dict(keywords=body_keywords(text), fee=body_fee(text), ai=ai, aiNote=note, bodyLen=len(text),
                tasks=find_tasks(lines), onsite=bool(re.search(ONSITE, text)), ocr=bool(ocr_lines))


def read_poster(data: bytes) -> list[str]:
    """포스터 이미지의 글자를 읽는다. 문자 인식 도구가 없으면 빈 목록."""
    try:
        import pytesseract
        from PIL import Image, ImageOps
        img = ImageOps.grayscale(Image.open(io.BytesIO(data)))
        scale = min(3.0, max(1.0, 2200 / img.width))
        if img.width * img.height * scale ** 2 > 40_000_000:
            scale = (40_000_000 / (img.width * img.height)) ** 0.5
        img = img.resize((int(img.width * scale), int(img.height * scale)))
        text = pytesseract.image_to_string(img, lang="kor+eng", config="--psm 11", timeout=60)
    except Exception as e:
        log.warning("포스터 읽기 실패: %s", type(e).__name__)
        return []
    lines = [clean(x) for x in text.splitlines()]
    return [x for x in lines if len(re.findall(r"[가-힣A-Za-z]", x)) >= 3]


def poster_urls(box, page_url: str) -> list[str]:
    if box is None:
        return []
    urls = [urljoin(page_url, i.get("src") or i.get("data-src") or "") for i in box.find_all("img")]
    return [u for u in dict.fromkeys(urls) if u.startswith("http") and not re.search(r"\.(?:gif|svg)(?:$|\?)|icon|btn", u)][:2]


def body_fee(text: str) -> str:
    """본문에 참가비·출품료 금액이 적혀 있으면 '유료'."""
    for m in re.finditer(r"(?:참가비|참가\s*비용|참가료|접수비|접수료|출품료|출품비|응모료|응모비|심사비)([^0-9]{0,15})(\d[\d,]*\s*(?:만|천)?\s*원)([^.\n]{0,12})", text):
        if not re.search(r"무료|없|지원|면제|지급", m[1] + m[3]) and parse_won(m[2]):
            return "유료"
    return ""


def body_keywords(text: str) -> list[str]:
    return [name for name, pat in BODY_TERMS.items() if re.search(pat, text)]


# ───────────── 위비티 ─────────────
WEVITY = "https://www.wevity.com/"
BADGE = {"SPECIAL", "IDEA", "신규", "HOT", "NEW", "BEST"}


def wevity_list_urls() -> list[str]:
    urls = [WEVITY + "?" + urlencode(dict(c="find", s=1, gub=1, gp=p)) for p in range(1, WEVITY_PAGES + 1)]
    urls += [WEVITY + "?" + urlencode(dict(c="find", s=1, mode="ing", gub=1, cidx=c, gp=1)) for c in WEVITY_CATEGORIES]
    return urls


def wevity_url(ix: str) -> str:
    return f"{WEVITY}?c=find&s=1&gub=1&gbn=view&ix={ix}"


def parse_wevity_list(html: bytes | str, base_day: date) -> list[dict]:
    """CSS 클래스 대신 링크 주소와 'D-n' 글자를 기준으로 행을 찾아 디자인 변경에 덜 민감하게 한다."""
    items = []
    for a in soup_of(html).find_all("a", href=re.compile(r"gbn=view")):
        ix = parse_qs(urlparse(a["href"]).query).get("ix", [""])[0]
        row = a.find_parent("li") or a.find_parent("tr")
        if not ix.isdigit() or row is None:
            continue
        row_text = clean(row.get_text(" "))
        n = dday_number(row_text)
        if n is None:                                  # 상단 배너이거나 이미 마감된 글
            continue

        for span in a.find_all(["span", "em", "i"]):
            if clean(span.get_text()).upper() in BADGE:
                span.decompose()
        title = clean(a.get_text(" "))

        fields = []
        node = row.find(string=re.compile(r"분야\s*:"))
        if node:
            raw = clean(node.parent.get_text(" ")).split(":", 1)[-1]
            fields = [f for f in (clean(x) for x in raw.split(",")) if f]

        organ = row.select_one(".organ")
        if organ is None:                              # 제목 칸 바로 다음 칸이 주최사
            cells = [c for c in row.find_all(recursive=False)]
            idx = next((i for i, c in enumerate(cells) if c is a or a in c.descendants), None)
            organ = cells[idx + 1] if idx is not None and idx + 1 < len(cells) else None
        host = re.sub(r"^주최사?\s*:\s*", "", clean(organ.get_text(" "))) if organ else ""

        if not title or (fields and set(fields) <= NOT_CONTEST):
            continue
        # D-n으로 추정한 마감일. 상세 페이지의 실제 날짜로 다시 덮어쓴다.
        items.append(new_item(
            id=f"wv-{ix}", source="위비티", title=title, host=host, fields=fields,
            deadline=(base_day + timedelta(days=n)).isoformat(), url=wevity_url(ix),
        ))
    return items


def labelled_li(soup: BeautifulSoup, label: str) -> str:
    """<li><span>응모대상</span> 제한없음</li> 형태에서 값을 꺼낸다."""
    for li in soup.find_all("li"):
        head = li.find(["span", "strong", "em", "b"])
        if head and re.sub(r"\s", "", head.get_text()) == re.sub(r"\s", "", label):
            return clean(clean(li.get_text(" "))[len(clean(head.get_text(" "))):])
    return ""


def parse_wevity_detail(html: bytes | str) -> dict:
    soup = soup_of(html)
    period = labelled_li(soup, "접수기간")
    dates = find_dates(period)
    if not dates:
        raise ParseError("위비티 상세: 접수기간을 찾지 못함")
    out = dict(
        start=dates[0].isoformat() if len(dates) > 1 else None,
        deadline=dates[-1].isoformat(), deadlineEstimated=False,
        target=labelled_li(soup, "응모대상"),
    )
    if host := labelled_li(soup, "주최/주관"):
        parts = list(dict.fromkeys(p for p in (clean(x) for x in host.split(" / ")) if p))
        out["host"] = " / ".join(parts)

    body, lines = "", []
    node = soup.find(string=re.compile(r"^\s*상세내용\s*$"))
    box = node.parent if node else None
    for _ in range(4):                                 # 제목 줄에서 본문 전체를 감싼 칸까지 올라간다
        up = box.parent if box is not None else None
        if up is None or up.name in ("body", "html") or labelled_li(up, "응모대상"):
            break                                      # 정보표까지 포함되기 직전에 멈춘다
        box = up
    if box is not None:
        lines = [x for x in text_lines(box) if not re.match(r"상세내용$|※ 본 내용은 참고|본 정보의 사실|반드시 주최사", x)]
        body = clean(" ".join(lines))

    total, first = labelled_li(soup, "총 상금"), labelled_li(soup, "1등 상금")
    out["prizeTotal"], out["prizeFirst"] = parse_won(total), parse_won(first)
    # '1천만원이하', '3천만원~1천만원'은 구간이므로 본문의 정확한 총상금이 있으면 그 값을 쓴다.
    out["prizeIsCap"] = bool(out["prizeTotal"] and re.search(r"이하|~", total))
    # 단, 본문 영역에 정보표가 섞여 구간 표기가 다시 잡힐 수 있으므로 '이하/이상/~'가 붙은 금액은 건너뛴다.
    if out["prizeIsCap"] or not out["prizeTotal"] or "이상" in total:
        for m in re.finditer(r"총\s*상금[^0-9]{0,12}(\d[\d,.\s억천백십만]*원)(?!\s*(?:이하|이상|~))", body):
            if won := parse_won(m[1]):
                out["prizeTotal"], out["prizeIsCap"], total = won, False, clean(m[1])
                break
    text = [(f"총 {total}" if re.search(r"\d", total) else total) if total else "", f"1등 {first}" if first else ""]
    if gift := re.search(r"기프티콘|상품권|커피\s*쿠폰|모바일\s*쿠폰", body):
        text.append(gift[0])
    out["prizeText"] = " · ".join(x for x in text if x)
    out["_lines"], out["_images"] = lines, poster_urls(box, WEVITY)
    return out


# ───────────── 콘테스트코리아 ─────────────
CK = "https://www.contestkorea.com/sub/"


def ck_list_urls() -> list[str]:
    def url(page=1, bcode="", word=""):
        return CK + "list.php?" + urlencode(dict(
            displayrow=12, int_gbn=1, Txt_sGn=1, Txt_key="all", Txt_word=word, Txt_bcode=bcode, page=page))
    return ([url(p) for p in range(1, CK_PAGES + 1)] + [url(p, bcode=CK_NAMING) for p in (1, 2)]
            + [url(word=w) for w in CK_SEARCHES])


def nearest_year(mmdd: str, anchor: date) -> date | None:
    """연도가 없는 '01.03'을 anchor와 가장 가까운 연도로 해석한다."""
    m = re.match(r"(\d{1,2})\.(\d{1,2})$", mmdd)
    options = []
    for y in (anchor.year - 1, anchor.year, anchor.year + 1):
        try:
            options.append(date(y, int(m[1]), int(m[2])))
        except (ValueError, TypeError):
            pass
    return min(options, key=lambda d: abs((d - anchor).days)) if options else None


def parse_ck_list(html: bytes | str, base_day: date) -> list[dict]:
    items = []
    for a in soup_of(html).find_all("a", href=re.compile(r"view\.php\?.*str_no=\d+")):
        q = parse_qs(urlparse(a["href"]).query)
        no, bcode = q["str_no"][0], q.get("Txt_bcode", [""])[0]
        row = a.find_parent("li")
        if row is None:
            continue
        row_text = clean(row.get_text(" "))
        n = dday_number(row_text)
        if n is None or "접수" not in row_text:         # 배너·심사중·마감
            continue

        parts = [clean(s) for s in a.stripped_strings]
        field = ""
        if len(parts) > 1 and (re.search(r"[•·∙]", parts[0]) or parts[0].startswith("The ")):
            field = re.sub(r"[•∙]", "·", parts.pop(0))
        title = clean(" ".join(parts))

        info = {}
        for li in row.find_all("li"):
            if m := re.match(r"(주최|대상)\s*\.?\s*(.+)", clean(li.get_text(" "))):
                info[m[1]] = m[2]
        end = base_day + timedelta(days=n)
        start = None
        if m := re.search(r"접수\s*(\d{1,2}\.\d{1,2})\s*~\s*(\d{1,2}\.\d{1,2})", row_text):
            end = nearest_year(m[2], end) or end
            start = nearest_year(m[1], end)
            if start and start > end:
                start = start.replace(year=start.year - 1)
        if not title:
            continue
        items.append(new_item(
            id=f"ck-{no}", source="콘테스트코리아", title=title, host=info.get("주최", ""),
            fields=[field] if field else [], start=start.isoformat() if start else None,
            deadline=end.isoformat(), deadlineEstimated=False,
            target=clean(re.sub(r"\s*,\s*", ", ", info.get("대상", "").replace("▶", ""))),
            fee="유료" if "유료 접수" in row_text else "",
            url=f"{CK}view.php?int_gbn=1&Txt_bcode={bcode}&str_no={no}",
        ))
    return items


def parse_ck_detail(html: bytes | str) -> dict:
    soup = soup_of(html)
    info = {}
    for th in soup.find_all("th"):
        if td := th.find_next_sibling("td"):
            info[re.sub(r"[\s.·]", "", th.get_text())] = clean(td.get_text(" "))
    dates = find_dates(info.get("접수기간", ""))
    if not dates:
        raise ParseError("콘테스트코리아 상세: 접수기간을 찾지 못함")
    out = dict(
        start=dates[0].isoformat() if len(dates) > 1 else None,
        deadline=dates[-1].isoformat(), deadlineEstimated=False,
    )
    if t := info.get("참가대상"):
        out["target"] = clean(re.sub(r"\s*,\s*", ", ", t.replace("▶", "")))
    if f := info.get("대표분야"):
        out["fields"] = [re.sub(r"[•∙]", "·", f)]
    if h := info.get("주최주관"):
        out["host"] = h
    if fee := info.get("참가비용"):
        out["fee"] = "유료" if "유료" in fee else "무료" if "무료" in fee else ""

    prize = info.get("시상내역", "")
    out["prizeText"] = prize[:120]
    if m := re.search(r"총\s*상금\s*:?\s*([^/)]+)", prize):
        out["prizeTotal"] = parse_won(m[1])
    if m := re.search(r"1위\s*:?\s*([^/)]+)", prize):
        out["prizeFirst"] = parse_won(m[1])

    # 사이트가 붙인 'AI 요약/분석'은 빼고 공고 항목만 훑는다.
    body = []
    for h2 in soup.find_all("h2"):
        if clean(h2.get_text()).startswith("AI"):
            continue
        for sib in h2.find_next_siblings():
            if sib.name in ("h1", "h2"):
                break
            body += text_lines(sib)
    # 끝에 붙는 사이트 자체 안내(공유 문구·AI 해시태그)는 공고 내용이 아니다.
    end = next((i for i, x in enumerate(body) if x.startswith("본 게시물은")), len(body))
    body = body[:end]
    poster = soup.find("img", alt=clean(soup.h1.get_text(" "))) if soup.h1 else None
    out["_lines"], out["_images"] = body, poster_urls(poster.parent if poster else None, CK)
    return out


# ───────────── 소통24(모두의 광장) ─────────────
SOTONG = "https://modu.go.kr/front/epilogue/"
# 작품·아이디어 공모가 아니라 사람을 뽑는 글
RECRUIT = r"모집|평가단|심사단|조사원|탐정단|참여단|자문단|서포터즈|기자단"


def sotong_url(bbs_id: str, page: str = "epilogueNewViewPage") -> str:
    return f"{SOTONG}{page}.do?menu_id=527&bbs_id={bbs_id}&pagetype=bbs"


def sotong_list_urls() -> list[str]:
    # 공고 화면이 목록을 채울 때 부르는 주소
    return [SOTONG + "epilogueNewList.do?" + urlencode(dict(
        pagetype="bbs", menu_id=527, date_range="all", search_code="title_contents", miv_pageNo=p))
        for p in range(1, SOTONG_PAGES + 1)]


def parse_sotong_list(html: bytes | str, base_day: date) -> list[dict]:
    links = soup_of(html).find_all("a", href=re.compile(r"epilogueNewViewPage\.do\?.*bbs_id=\w+"))
    if not links:
        raise ParseError("소통24 목록: 공고를 찾지 못함")
    items = []
    for a in links:
        dates = find_dates(clean((a.select_one(".ac_period") or a).get_text(" ")))
        head = a.select_one(".ac_title")
        if not dates or head is None or dates[-1] < base_day:
            continue
        title, host = clean(head.get_text(" ")), ""
        if m := re.match(r"【([^】]+)】\s*(.+)", title):
            host, title = clean(m[1]), m[2]
        title = re.sub(r"\s*(?:개최|실시)?\s*(?:공고|안내|알림)$", "", title)
        org = a.select_one(".ac_instt")
        bbs_id = parse_qs(urlparse(a["href"]).query)["bbs_id"][0]
        items.append(new_item(
            id=f"st-{bbs_id}", source="소통24", title=title, host=host or clean(org.get_text(" ") if org else ""),
            start=dates[0].isoformat() if len(dates) > 1 else None, deadline=dates[-1].isoformat(),
            deadlineEstimated=False, url=sotong_url(bbs_id),
        ))
    return items


def is_simple_task(c: dict) -> bool:
    """'모집' 글은 온라인으로 결과물만 내면 되는 것만 남긴다(예: 누리집 오류 제보)."""
    if not re.search(RECRUIT, c["title"]) or "공모" in c["title"]:
        return True
    return bool(c["tasks"]) and not c["onsite"]


def parse_sotong_detail(html: bytes | str) -> dict:
    box = soup_of(html).select_one(".editor-content")
    if box is None:
        raise ParseError("소통24 상세: 본문을 찾지 못함")
    lines = text_lines(box)
    body = clean(" ".join(lines))
    out = dict(_lines=lines, _images=poster_urls(box, SOTONG))
    if m := re.search(r"(?:참가|응모|참여|공모|지원|신청)\s*(?:자격|대상)\s*\)?\s*[:：]?\s*([^\n■□※○●▶❍]{2,60})", "\n".join(lines)):
        out["target"] = clean(m[1])
    if m := re.search(r"총\s*상금[^0-9]{0,12}(\d[\d,.\s억천백십만]*원)", body):
        out["prizeTotal"], out["prizeText"] = parse_won(m[1]), f"총 {clean(m[1])}"
    elif m := re.search(r"기프티콘|상품권|커피\s*쿠폰|모바일\s*쿠폰", body):
        out["prizeText"] = m[0]
    return out


# ───────────── 수집·병합 ─────────────
SOURCES = [
    dict(name="위비티", base=WEVITY, urls=wevity_list_urls, parse=parse_wevity_list, detail=parse_wevity_detail),
    dict(name="콘테스트코리아", base=CK, urls=ck_list_urls, parse=parse_ck_list, detail=parse_ck_detail),
    # 진행 중인 공모가 한두 건뿐인 날도 있어 최소 건수를 두지 않는다(목록이 비면 해석 단계에서 실패 처리).
    dict(name="소통24", base=SOTONG, urls=sotong_list_urls, parse=parse_sotong_list, detail=parse_sotong_detail,
         detail_url=lambda c: sotong_url(c["id"][3:], "epilogueNewView"), min=0, keep=is_simple_task),
]
DETAIL_KEYS = ("host", "fields", "start", "deadline", "deadlineEstimated", "target", "prizeText", "prizeTotal",
               "prizeFirst", "prizeIsCap", "fee", "keywords", "detailed",
               "ai", "aiNote", "bodyLen", "tasks", "onsite", "ocr")


def is_open(c: dict, day: date) -> bool:
    return bool(c.get("deadline")) and c["deadline"] >= day.isoformat()


def collect(src: dict, old: dict[str, dict], day: date) -> list[dict]:
    """한 사이트를 수집한다. 목록을 제대로 읽지 못하면 예외를 던진다."""
    f = Fetcher(src["base"])
    found: dict[str, dict] = {}
    errors = 0
    urls = src["urls"]()
    for url in urls:
        try:
            for c in src["parse"](f.get(url), day):
                found.setdefault(c["id"], c)
        except PermissionError:
            raise
        except Exception as e:                          # 한 페이지 실패는 건너뛴다
            errors += 1
            log.warning("[%s] 목록 실패: %s (%s)", src["name"], url, e)
    if len(found) < src.get("min", MIN_ITEMS) or errors == len(urls):
        raise ParseError(f"목록에서 {len(found)}건만 읽음 (오류 {errors}건) - 사이트 구조 변경 의심")

    # 뒤 페이지로 밀려난 기존 글도 마감 전까지는 유지한다.
    for cid, prev in old.items():
        if prev["source"] == src["name"]:
            found.setdefault(cid, prev)

    merged_before = {a["id"] for c in old.values() for a in c.get("alt", [])
                     if c.get("detailed") == DETAIL_VERSION}
    todo = []
    for cid, c in found.items():
        if cid in merged_before:                       # 이미 다른 글과 합쳐진 중복
            continue
        prev = old.get(cid)
        if prev and prev.get("detailed") == DETAIL_VERSION:
            gap = abs((date.fromisoformat(prev["deadline"]) - date.fromisoformat(c["deadline"])).days)
            if gap <= 1:                               # 이미 받은 상세 정보 재사용
                c.update({k: prev[k] for k in DETAIL_KEYS if k in prev})
                continue
        todo.append(c)                                 # 새 글이거나 마감이 연장된 글
    todo.sort(key=lambda c: c["deadline"])
    fails = posters = 0
    for c in todo[:MAX_DETAILS]:
        try:
            # 위비티의 gbn=view는 조회수 처리 후 gbn=viewok로 이동하므로 최종 주소를 바로 연다.
            info = src["detail"](f.get(
                src["detail_url"](c) if "detail_url" in src else c["url"].replace("gbn=view&", "gbn=viewok&")))
            lines, images, ocr_lines = info.pop("_lines"), info.pop("_images"), []
            if len(" ".join(lines)) < 250 and posters < OCR_LIMIT:      # 내용이 포스터에만 있는 공고
                for url in images:
                    if urlparse(url).netloc.removeprefix("www.") != urlparse(src["base"]).netloc.removeprefix("www."):
                        continue                       # robots.txt를 확인한 사이트의 이미지만 받는다
                    posters += 1
                    try:
                        ocr_lines += read_poster(f.get(url))
                    except Exception as e:
                        log.warning("[%s] 포스터를 받지 못함: %s", src["name"], type(e).__name__)
            found_in_body = analyze(lines, ocr_lines)
            info["fee"] = info.get("fee") or found_in_body.pop("fee")
            c.update({**found_in_body, **info})
            c["detailed"] = DETAIL_VERSION
            fails = 0
        except Exception as e:
            log.warning("[%s] 상세 실패: %s (%s)", src["name"], c["title"], e)
            fails += 1
            if isinstance(e, PermissionError) or fails >= 5:
                log.warning("[%s] 상세 수집을 멈추고 목록 정보만 사용", src["name"])
                break
    log.info("[%s] 목록 %d건, 새로 확인할 상세 %d건, 포스터 %d장", src["name"], len(found), len(todo), posters)
    return [c for c in found.values() if src.get("keep", lambda _: True)(c)]


def similar(a: dict, b: dict) -> bool:
    """서로 다른 사이트에 조금 다른 제목으로 올라온 같은 공모전인지(마감일이 같고 제목·주최가 비슷)."""
    if a["source"] == b["source"] or a["deadline"] != b["deadline"]:
        return False
    ta, tb = (re.sub(r"공모전?$|콘테스트$", "", norm(x["title"])) for x in (a, b))
    ha, hb = norm(a["host"]), norm(b["host"])
    if min(len(ta), len(tb)) < 6 or not ha or not hb:
        return False
    host_ok = ha in hb or hb in ha or difflib.SequenceMatcher(None, ha, hb).ratio() >= 0.5
    title_ok = ta in tb or tb in ta or difflib.SequenceMatcher(None, ta, tb).ratio() >= 0.8
    return host_ok and title_ok


def dedupe(items: list[dict]) -> list[dict]:
    """1) URL  2) 제목+주최 해시  3) 제목·마감일이 같은 글  4) 다른 사이트의 비슷한 글"""
    out: list[dict] = []
    seen: dict[str, dict] = {}
    for c in items:
        keys = [c["url"], title_host_hash(c)]
        if len(norm(c["title"])) >= 6:
            keys.append(f"{norm(c['title'])}@{c['deadline']}")
        twin = next((seen[k] for k in keys if k in seen), None)
        if twin is None:
            twin = next((x for x in out if similar(x, c)), None)
        if twin is None:
            c = {**c, "alt": []}
            out.append(c)
        elif twin["id"] != c["id"]:
            twin["alt"].append(dict(id=c["id"], source=c["source"], url=c["url"]))
            for k in ("prizeText", "prizeTotal", "prizeFirst", "target", "start", "fee"):
                twin[k] = twin.get(k) or c.get(k)
            if c["fee"] == "유료":
                twin["fee"] = "유료"
            if c["ai"] == "ban" or not twin["ai"]:     # 한쪽 공고에라도 금지 문구가 있으면 금지
                twin["ai"], twin["aiNote"] = c["ai"] or twin["ai"], c["aiNote"] or twin["aiNote"]
            twin["tasks"] = list(dict.fromkeys(twin["tasks"] + c["tasks"]))
            twin["bodyLen"] = max(twin["bodyLen"], c["bodyLen"])
            twin["keywords"] = list(dict.fromkeys(twin["keywords"] + c["keywords"]))
        for k in keys:
            seen.setdefault(k, twin or c)
    return out


# ───────────── 저장(비밀번호가 있으면 암호화) ─────────────
def password() -> str:
    return os.environ.get("APP_PASSWORD", "").strip()


def derive_key(pw: str, salt: bytes) -> bytes:
    return hashlib.pbkdf2_hmac("sha256", pw.encode(), salt, KDF_ITER, 32)


def encrypt(plain: bytes, pw: str, salt: bytes) -> str:
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    iv = os.urandom(12)
    b64 = lambda x: base64.b64encode(x).decode()
    box = AESGCM(derive_key(pw, salt)).encrypt(iv, plain, None)
    return json.dumps(dict(v=1, iter=KDF_ITER, salt=b64(salt), iv=b64(iv), data=b64(box)))


def decrypt(text: str, pw: str) -> tuple[bytes, bytes]:
    """(평문, salt). 비밀번호가 다르면 예외."""
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    j = {k: base64.b64decode(v) for k, v in json.loads(text).items() if k in ("salt", "iv", "data")}
    return AESGCM(derive_key(pw, j["salt"])).decrypt(j["iv"], j["data"], None), j["salt"]


def load_old() -> tuple[list[dict], bytes]:
    """기존 목록과 salt. salt를 유지해야 '이 기기에서 기억하기'가 갱신 후에도 계속 통한다."""
    pw, salt = password(), os.urandom(16)
    try:
        if pw and enc_path().exists():
            raw, salt = decrypt(enc_path().read_text("utf-8"), pw)
        elif OUT.exists():
            raw = OUT.read_bytes()
        else:
            return [], salt
        return [new_item(**c) for c in json.loads(raw)["contests"]], salt
    except Exception as e:
        log.warning("기존 데이터를 읽지 못해 새로 만듭니다(비밀번호를 바꿨다면 정상): %s", type(e).__name__)
        return [], salt


def enc_path() -> Path:
    return OUT.with_name("contests.enc.json")


def save(contests: list[dict], salt: bytes) -> None:
    """임시 파일에 다 쓴 뒤 교체해서, 중간에 끊겨도 기존 파일이 깨지지 않게 한다."""
    OUT.parent.mkdir(parents=True, exist_ok=True)
    data = dict(updatedAt=datetime.now(KST).isoformat(timespec="seconds"), count=len(contests), contests=contests)
    text, target = json.dumps(data, ensure_ascii=False, indent=1) + "\n", OUT
    if password():
        text, target = encrypt(text.encode(), password(), salt) + "\n", enc_path()
        decrypt(text, password())                      # 다시 풀리는지 확인한 뒤에만 교체
    tmp = target.with_suffix(".tmp")
    tmp.write_text(text, "utf-8")
    json.loads(tmp.read_text("utf-8"))
    os.replace(tmp, target)
    if password():
        OUT.unlink(missing_ok=True)                    # 암호화하지 않은 파일은 남기지 않는다


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true", help="저장하지 않고 결과만 출력")
    args = ap.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(levelname)s %(message)s")

    day = today()
    if enc_path().exists() and not password():
        log.error("암호화된 데이터가 있는데 APP_PASSWORD 시크릿이 없습니다. 공개 상태로 저장하지 않도록 중단합니다.")
        return 1
    old, salt = load_old()
    # 중복으로 합쳐진 글은 대표 글 하나만 남아 있으므로 대표 id 기준으로 재사용한다.
    old_by_id = {c["id"]: c for c in old if is_open(c, day)}
    items, ok = [], 0
    for src in SOURCES:
        try:
            items += collect(src, old_by_id, day)
            ok += 1
        except Exception as e:
            log.error("[%s] 수집 실패, 기존 데이터를 유지합니다: %s", src["name"], e)
            items += [c for c in old_by_id.values() if c["source"] == src["name"]]
    if not ok:
        log.error("모든 사이트 수집에 실패해 JSON을 저장하지 않습니다.")
        return 1

    contests = sorted(dedupe([c for c in items if is_open(c, day)]), key=lambda c: (c["deadline"], c["id"]))
    if args.dry_run:
        print(json.dumps(contests, ensure_ascii=False, indent=1))
        return 0
    if (enc_path() if password() else OUT).exists() and contests == old:
        log.info("변경 없음")
        return 0
    save(contests, salt)
    log.info("저장 완료: %d건%s", len(contests), " (암호화)" if password() else "")
    return 0


if __name__ == "__main__":
    sys.exit(main())
