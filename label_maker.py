# -*- coding: utf-8 -*-
"""
Shapefile 폴리곤 정상/비정상 라벨링 도구 (label maker)

- .shp/.shx/.dbf/.cpg 를 열어 폴리곤을 하나씩 순회하며 라벨링한다.
- 속성 isNormal (정수형) 을 추가한다. 이미 있으면 그대로 두고 값도 건드리지 않는다.
- 이미지 가장자리에 닿은 폴리곤은 화면에 표시하지 않고 순회에서도 제외한다.
- 정상 = 1, 비정상 = 0, 애매함 = 2.
- 모든 대상 폴리곤을 라벨링하면 "Complete!" 를 띄우고 저장한다.
- '다시 라벨링하기' 는 원본 isNormal 을 그대로 두고 isNormal2 에 전체를 다시 라벨링한다.
- '문제 검토' 는 문제 목록 파일(PROBLEM_LIST_FILE)에 적힌 이 SHP 의 id 들(모델이 틀린 것 등)을
  적힌 순서 그대로 하나씩 보여준다.
- 항공영상(.tif)을 아래 레이어로, 폴리곤을 위 레이어로 겹쳐 보여준다.
  같은 이름의 영상이 같은 폴더 또는 ../image/ 에 있으면 자동으로 연다.
  (데이터/image/demo_07.tif  <->  데이터/shp/demo_07.shp)
  좌표계는 x = col, y = -row (픽셀 좌표).
- 폴리곤 채움 투명도 / 외곽선 두께 / 색(미분류·정상·비정상·현재)을 UI에서 조절한다.

실행:  python label_maker.py [경로.shp]
필요:  pip install pyshp pillow
"""

from __future__ import annotations

import bisect
import ctypes
import math
import os
import queue
import random
import re
import shutil
import sys
import threading
import time
import tkinter as tk
from tkinter import colorchooser, filedialog, messagebox, ttk

import shapefile

try:
    from PIL import Image, ImageColor, ImageDraw, ImageFilter, ImageTk
except ImportError:
    print("Pillow 가 필요합니다:  pip install pillow", file=sys.stderr)
    raise

Image.MAX_IMAGE_PIXELS = None  # 1억 화소가 넘는 큰 항공영상은 기본 한도를 넘는다

FIELD_NAME = "isNormal"
RELABEL_FIELD = "isNormal2"   # '다시 라벨링' 결과를 쓰는 필드 (원본 isNormal 은 건드리지 않음)
FIELD_TYPE = ("N", 10, 0)     # 정수 (0 / 1 / 2)
ENCODING_CANDIDATES = ("utf-8", "cp949", "latin-1")
AUTOSAVE_EVERY = 10
IMAGE_EXTS = (".tif", ".tiff", ".png", ".jpg", ".jpeg")

COL_BG = "#ffffff"
COL_EXTENT = "#ff9800"
COL_EDGE = "#bdbdbd"
DEFAULT_COLORS = {
    "unlabeled": "#ffeb3b",   # 미분류
    "normal": "#4caf50",      # 정상(1)
    "abnormal": "#f44336",    # 비정상(0)
    "ambiguous": "#d500f9",   # 애매함(2)
    "current": "#00e5ff",     # 현재 선택
}
LABEL_NAMES = {1: "정상 (1)", 0: "비정상 (0)", 2: "애매함 (2)"}
LABEL_COLOR_KEYS = {1: "normal", 0: "abnormal", 2: "ambiguous"}
FX_DURATION = 0.6       # 파티클 버스트 지속 시간(초)
# '문제 검토' 가 읽는 id 목록 (이 스크립트와 같은 폴더)
#   다른 목록을 쓰려면 그 내용을 문제목록.txt 에 덮어쓰거나, 아래 파일 이름을 고치면 된다
PROBLEM_LIST_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "문제목록.txt")
SHORT_LABEL = {1: "정상", 0: "비정상", 2: "애매", None: "미분류"}


def load_problem_lists(path):
    """문제 목록 파일을 읽어 {shp 번호(소문자): [(분류 이름, [id, ...]), ...]} 로 돌려준다.

    "demo_05 · 놓친 비정상 (비정상인데 정상 판정) 158개" 같은 머리줄 아래에 오는 정수들이
    그 분류의 id 이고, 적힌 순서를 그대로 지킨다. ``` 줄, # 줄, 빈 줄은 무시한다.
    """
    try:
        with open(path, encoding="utf-8-sig") as f:
            text = f.read()
    except UnicodeDecodeError:
        with open(path, encoding="cp949") as f:   # 메모장에서 ANSI 로 저장한 경우
            text = f.read()
    lists, current = {}, None
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or line.startswith("```"):
            continue
        m = re.match(r"^(\S+?)\s*[·|]\s*(.+)$", line)
        if m:
            name = re.sub(r"\s*\d+\s*개\s*$", "", m.group(2)).strip()
            current = []
            lists.setdefault(m.group(1).lower(), []).append((name, current))
        elif current is not None and re.fullmatch(r"[\d\s,]+", line):
            current.extend(int(t) for t in re.split(r"[\s,]+", line) if t)
    return lists


def lighten(hexcol, f):
    """#rrggbb 를 흰색 쪽으로 f(0~1) 만큼 섞는다."""
    r, g, b = ImageColor.getrgb(hexcol)
    return "#%02x%02x%02x" % tuple(int(c + (255 - c) * f) for c in (r, g, b))


def sample_outline(rings, n):
    """화면 좌표 링들의 외곽선을 따라 등간격으로 n 개 점을 뽑는다 (파티클 출발점)."""
    segs, total = [], 0.0
    for ring in rings:
        m = len(ring)
        for i in range(m):
            x0, y0 = ring[i]
            x1, y1 = ring[(i + 1) % m]
            length = math.hypot(x1 - x0, y1 - y0)
            if length > 0:
                segs.append((x0, y0, x1, y1, length))
                total += length
    if not segs:
        return []
    out, step, acc, si = [], total / n, 0.0, 0
    for k in range(n):
        target = step * (k + 0.5)
        while si < len(segs) - 1 and acc + segs[si][4] < target:
            acc += segs[si][4]
            si += 1
        x0, y0, x1, y1, length = segs[si]
        f = min(1.0, max(0.0, (target - acc) / length))
        out.append((x0 + (x1 - x0) * f, y0 + (y1 - y0) * f))
    return out
HELP_TEXT = (
    "Q (또는 0) :  비정상(0) 으로 표시하고 다음 미분류로\n"
    "W (또는 1) :  정상(1) 로 표시하고 다음 미분류로\n"
    "E (또는 2) :  애매함(2) 으로 표시하고 다음 미분류로\n"
    "U :  현재 폴리곤 라벨 지우기\n"
    "A / D  (← / → / Space) :  이전 / 다음 폴리곤\n"
    "Tab :  다음 미분류 폴리곤\n"
    "F :  현재 폴리곤에 화면 맞춤 (크기는 레이어 탭의 '자동 확대 크기')\n"
    "H :  폴리곤 레이어 전체 켜기 / 끄기\n"
    "R (누르고 있는 동안) :  현재 폴리곤 숨김, 떼면 다시 표시\n"
    "+ / - , 마우스 휠 :  확대 / 축소\n"
    "드래그 :  이동,   클릭 :  그 폴리곤 선택\n"
    "Ctrl+S :  저장\n"
    "\n"
    "[레이어 탭 → 검토 시작…]  애매한 것만 / 모두 를 id 순으로 하나씩 다시 라벨링\n"
    "[레이어 탭 → 다시 라벨링하기]  원본 isNormal 은 그대로 두고 isNormal2 에 전체를 다시 라벨링\n"
    f"[레이어 탭 → 문제 검토…]  {os.path.basename(PROBLEM_LIST_FILE)} 에 적힌 이 SHP 의 id 들을 적힌 순서 그대로 하나씩 검토\n"
    "      (목록 끝에서 D 를 누르면 문제 검토 완료)\n"
    "      S :  원본 라벨 그대로 확정하고 다음으로 (다시 라벨링 / 문제 검토 중에만)\n"
    "[효과 탭]  파티클 버스트 켜기/끄기, 라벨 후 다음으로 넘어가는 지연 시간"
)


# --------------------------------------------------------------------------- #
# shapefile helpers
# --------------------------------------------------------------------------- #
def iter_rings(shape):
    """폴리곤의 각 링(외곽/구멍)을 좌표 리스트로 순회."""
    pts = shape.points
    if not pts:
        return
    parts = list(shape.parts) + [len(pts)]
    for i in range(len(parts) - 1):
        ring = pts[parts[i]:parts[i + 1]]
        if len(ring) >= 2:
            yield ring


def shape_area(shape):
    """구멍을 제외한 폴리곤 면적(신발끈 공식)."""
    total = 0.0
    for ring in iter_rings(shape):
        s = 0.0
        for i in range(len(ring) - 1):
            x1, y1 = ring[i][0], ring[i][1]
            x2, y2 = ring[i + 1][0], ring[i + 1][1]
            s += x1 * y2 - x2 * y1
        total += s / 2.0
    return abs(total)


def point_in_shape(shape, x, y):
    """even-odd 규칙 점 포함 판정 (구멍 포함)."""
    inside = False
    for ring in iter_rings(shape):
        for i in range(len(ring) - 1):
            x1, y1 = ring[i][0], ring[i][1]
            x2, y2 = ring[i + 1][0], ring[i + 1][1]
            if (y1 > y) != (y2 > y):
                xin = x1 + (y - y1) * (x2 - x1) / (y2 - y1)
                if x < xin:
                    inside = not inside
    return inside


def read_cpg(base):
    path = base + ".cpg"
    if os.path.exists(path):
        try:
            with open(path, "r", encoding="ascii", errors="ignore") as fh:
                enc = fh.read().strip()
            if enc:
                return enc
        except OSError:
            pass
    return None


def normalize_value(v):
    """dbf 값 -> None 또는 int."""
    if v is None:
        return None
    if isinstance(v, str):
        v = v.strip()
        if not v:
            return None
        try:
            return int(float(v))
        except ValueError:
            return None
    if isinstance(v, bool):
        return int(v)
    if isinstance(v, (int, float)):
        return int(v)
    return None


def find_image_for(shp_path):
    """shp 와 같은 이름의 영상을 같은 폴더 또는 ../image/ 에서 찾는다."""
    d = os.path.dirname(shp_path)
    name = os.path.splitext(os.path.basename(shp_path))[0]
    dirs = [d, os.path.join(os.path.dirname(d), "image"), os.path.join(d, "image")]
    for folder in dirs:
        for ext in IMAGE_EXTS:
            p = os.path.join(folder, name + ext)
            if os.path.exists(p):
                return p
    return None


class Dataset:
    """shapefile 하나를 메모리에 올려 두고 라벨을 관리한다."""

    def __init__(self, path):
        self.path = os.path.abspath(path)
        self.base = os.path.splitext(self.path)[0]

        encodings = []
        cpg = read_cpg(self.base)
        if cpg:
            encodings.append(cpg)
        encodings += [e for e in ENCODING_CANDIDATES if e.lower() != (cpg or "").lower()]

        last_err = None
        for enc in encodings:
            try:
                with shapefile.Reader(self.path, encoding=enc) as r:
                    self.shape_type = r.shapeType
                    self.fields = [f for f in r.fields if f[0] != "DeletionFlag"]
                    self.shapes = r.shapes()
                    self.records = [list(rec) for rec in r.records()]
                    self.bbox = list(r.bbox)
                self.encoding = enc
                break
            except (UnicodeDecodeError, LookupError) as exc:
                last_err = exc
        else:
            raise RuntimeError(f"dbf 인코딩을 판별하지 못했습니다: {last_err}")

        # 레코드 길이가 필드 수보다 짧은 비정상 dbf 방어 (필드를 추가하기 전에 맞춰 둔다)
        for rec in self.records:
            while len(rec) < len(self.fields):
                rec.append(None)

        # isNormal 필드: 있으면 그대로, 없으면 새로 만든다 (기존 값은 절대 덮어쓰지 않음)
        self.orig_index, self.field_created = self.ensure_field(FIELD_NAME)
        # 지금 라벨을 읽고 쓰는 필드. 평소엔 isNormal, '다시 라벨링' 중엔 isNormal2
        self.field_index = self.orig_index

        self.bboxes = []
        for s in self.shapes:
            self.bboxes.append(tuple(s.bbox) if s.points else None)

        self.extent = list(self.bbox)  # 이미지 경계. 영상을 열면 영상 크기로 바뀐다.
        self.edge_flags = []
        self.order = []
        self.dirty = False
        self.tolerance = self.default_tolerance()
        self.recompute_edges()

    # -- 가장자리 판정 ------------------------------------------------------ #
    def default_tolerance(self):
        w = self.extent[2] - self.extent[0]
        h = self.extent[3] - self.extent[1]
        return max(w, h) * 1e-6

    def set_extent(self, xmin, ymin, xmax, ymax):
        self.extent = [xmin, ymin, xmax, ymax]
        self.recompute_edges()

    def set_tolerance(self, tol):
        self.tolerance = float(tol)
        self.recompute_edges()

    def recompute_edges(self):
        xmin, ymin, xmax, ymax = self.extent
        tol = self.tolerance
        self.edge_flags = []
        for bb in self.bboxes:
            if bb is None:  # null shape 도 대상에서 제외
                self.edge_flags.append(True)
                continue
            touch = (
                bb[0] <= xmin + tol
                or bb[1] <= ymin + tol
                or bb[2] >= xmax - tol
                or bb[3] >= ymax - tol
            )
            self.edge_flags.append(touch)
        self.order = [i for i, e in enumerate(self.edge_flags) if not e]

    # -- 필드 --------------------------------------------------------------- #
    def ensure_field(self, name):
        """name 필드의 (인덱스, 새로 만들었는지). 없으면 빈 값으로 만들고, 있으면 값을 그대로 둔다."""
        for i, f in enumerate(self.fields):
            if f[0].lower() == name.lower():
                return i, False
        self.fields.append([name, *FIELD_TYPE])
        for rec in self.records:
            rec.append(None)
        return len(self.fields) - 1, True

    def set_active_field(self, index):
        """label()/set_label() 이 읽고 쓸 필드를 바꾼다."""
        self.field_index = index

    # -- 라벨 --------------------------------------------------------------- #
    def label(self, idx):
        return normalize_value(self.records[idx][self.field_index])

    def set_label(self, idx, value):
        self.records[idx][self.field_index] = value
        self.dirty = True

    def orig_label(self, idx):
        """원본 isNormal 값 (다시 라벨링 중에도 항상 원본)."""
        return normalize_value(self.records[idx][self.orig_index])

    def changed_count(self):
        """다시 라벨링한 값이 원본과 다른 폴리곤 수."""
        if self.field_index == self.orig_index:
            return 0
        n = 0
        for i in self.order:
            v = self.label(i)
            if v is not None and v != self.orig_label(i):
                n += 1
        return n

    def find_by_id(self, value):
        """'id' 필드가 있으면 그 값으로, 없으면 FID(레코드 번호)로 폴리곤을 찾는다. 없으면 None."""
        names = [f[0].lower() for f in self.fields]
        if "id" in names:
            col = names.index("id")
            for i, rec in enumerate(self.records):
                try:
                    if int(rec[col]) == value:
                        return i
                except (TypeError, ValueError):
                    continue
            return None
        return value if 0 <= value < len(self.shapes) else None

    def index_by_id(self):
        """{id 값: FID} 한 번에 만들기 (find_by_id 와 같은 규칙, 같은 id 가 여럿이면 첫 번째)."""
        names = [f[0].lower() for f in self.fields]
        if "id" not in names:
            return {i: i for i in range(len(self.shapes))}
        col = names.index("id")
        out = {}
        for i, rec in enumerate(self.records):
            try:
                out.setdefault(int(rec[col]), i)
            except (TypeError, ValueError):
                continue
        return out

    def is_labeled(self, idx):
        return self.label(idx) in LABEL_NAMES

    def counts(self):
        normal = abnormal = ambiguous = unlabeled = 0
        for i in self.order:
            v = self.label(i)
            if v == 1:
                normal += 1
            elif v == 0:
                abnormal += 1
            elif v == 2:
                ambiguous += 1
            else:
                unlabeled += 1
        return normal, abnormal, ambiguous, unlabeled

    def first_unlabeled_pos(self):
        for pos, idx in enumerate(self.order):
            if not self.is_labeled(idx):
                return pos
        return None

    # -- 저장 --------------------------------------------------------------- #
    def save(self):
        # pyshp 는 target 의 확장자를 떼어내므로 점(.) 없는 이름을 써야 한다
        tmp = self.base + "__labeltmp"
        w = shapefile.Writer(tmp, shapeType=self.shape_type, encoding=self.encoding)
        try:
            for f in self.fields:
                w.field(f[0], f[1], f[2], f[3])
            for shp, rec in zip(self.shapes, self.records):
                w.shape(shp)
                w.record(*rec)
        finally:
            w.close()

        exts = (".shp", ".shx", ".dbf")
        # 최초 저장 시 원본을 <이름>.bak.* 로 한 번만 백업
        for ext in exts:
            src = self.base + ext
            bak = self.base + ".bak" + ext
            if os.path.exists(src) and not os.path.exists(bak):
                shutil.copy2(src, bak)
        for ext in exts:
            os.replace(tmp + ext, self.base + ext)
        self.dirty = False


class BackgroundImage:
    """항공영상. 축소 피라미드를 미리 만들어 두고 화면에 필요한 부분만 잘라 쓴다."""

    def __init__(self, path):
        img = Image.open(path)
        img.load()
        if img.mode != "RGB":
            img = img.convert("RGB")
        self.path = path
        self.width, self.height = img.size
        self.levels = [(1, img)]
        for f in (4, 16):
            if self.width // f > 0 and self.height // f > 0:
                self.levels.append((f, img.reduce(f)))
        self._stretch = None   # 자동 대비용 채널별 (lo, hi) — 처음 쓸 때 한 번만 계산
        self._lut_cache = {}

    # -- 영상 보정 (내용을 지어내지 않는 보정만: LUT + 언샤프 마스크) ---------- #
    def _stretch_ranges(self):
        """전체 영상(최소 축소본) 히스토그램에서 채널별 1%~99% 구간.
        화면 일부가 아니라 전체 기준이라 이동/확대해도 밝기가 흔들리지 않는다."""
        if self._stretch is None:
            small = self.levels[-1][1]
            hist = small.histogram()
            n = small.width * small.height
            ranges = []
            for c in range(3):
                h = hist[c * 256:(c + 1) * 256]
                lo, hi, cum = 0, 255, 0
                for i in range(256):
                    cum += h[i]
                    if cum >= n * 0.01:
                        lo = i
                        break
                cum = 0
                for i in range(255, -1, -1):
                    cum += h[i]
                    if cum >= n * 0.01:
                        hi = i
                        break
                if hi - lo < 8:
                    lo, hi = 0, 255
                ranges.append((lo, hi))
            self._stretch = ranges
        return self._stretch

    def _lut(self, autocontrast, contrast):
        key = (bool(autocontrast), int(contrast))
        lut = self._lut_cache.get(key)
        if lut is None:
            gain = 1.0 + key[1] / 100.0 * 1.5   # 대비 0..100 → 1.0..2.5 배 (128 기준)
            ranges = self._stretch_ranges() if key[0] else [(0, 255)] * 3
            lut = []
            for lo, hi in ranges:
                span = float(max(1, hi - lo))
                for i in range(256):
                    v = (i - lo) * 255.0 / span
                    v = (v - 128.0) * gain + 128.0
                    lut.append(int(min(255, max(0, round(v)))))
            self._lut_cache[key] = lut
        return lut

    def _enhance(self, img, opts):
        if opts.get("autocontrast") or int(opts.get("contrast", 0)) > 0:
            img = img.point(self._lut(opts.get("autocontrast", False), opts.get("contrast", 0)))
        s = int(opts.get("sharpen", 0))
        if s > 0:
            img = img.filter(ImageFilter.UnsharpMask(radius=1.2, percent=s * 3, threshold=2))
        return img

    def render(self, vx0, vy0, vx1, vy1, scale, opts=None):
        """맵 좌표 뷰(vx0..vx1, vy0..vy1)를 화면 배율 scale 로 그린 PIL 이미지와
        그 좌상단의 맵 좌표를 돌려준다. 영상 밖이면 None.
        opts: {"smooth": bool, "autocontrast": bool, "contrast": 0..100, "sharpen": 0..100}"""
        col0 = max(0.0, vx0)
        col1 = min(float(self.width), vx1)
        row0 = max(0.0, -vy1)
        row1 = min(float(self.height), -vy0)
        if col1 <= col0 or row1 <= row0:
            return None, None

        factor, level = self.levels[0]
        for f, lv in self.levels:
            if f * scale <= 1.0:
                factor, level = f, lv
        box = (int(col0 / factor), int(row0 / factor),
               max(int(col0 / factor) + 1, int(col1 / factor + 0.999)),
               max(int(row0 / factor) + 1, int(row1 / factor + 0.999)))
        # 실제로 잘라낸 픽셀 영역을 맵 좌표로 환산 (정수 반올림 오차 보정)
        mc0, mr0 = box[0] * factor, box[1] * factor
        mc1, mr1 = box[2] * factor, box[3] * factor
        sw = max(1, int(round((mc1 - mc0) * scale)))
        sh = max(1, int(round((mr1 - mr0) * scale)))
        if sw * sh > 30_000_000:
            return None, None
        opts = opts or {}
        crop = level.crop(box)
        if scale >= 1.0:
            # 확대: 작은 원본 조각에 보정을 먼저 적용하고(빠름) 키운다
            crop = self._enhance(crop, opts)
            resample = Image.LANCZOS if opts.get("smooth", True) else Image.NEAREST
            return crop.resize((sw, sh), resample), (mc0, -mr0)
        # 축소: 화면 크기로 줄인 뒤 보정 (그쪽이 픽셀 수가 적다)
        out = crop.resize((sw, sh), Image.BILINEAR)
        return self._enhance(out, opts), (mc0, -mr0)


# --------------------------------------------------------------------------- #
# GUI
# --------------------------------------------------------------------------- #
class App(tk.Tk):
    def __init__(self, initial_path=None):
        super().__init__()
        self.title("폴리곤 라벨러 - isNormal")
        # 화면 크기에 맞춰 창 크기 결정 (작은 노트북 화면에서도 옆 패널이 잘리지 않게)
        sw, sh = self.winfo_screenwidth(), self.winfo_screenheight()
        w, h = min(1280, sw - 40), min(900, sh - 90)
        self.geometry(f"{w}x{h}+{max(0, (sw - w) // 2)}+{max(0, (sh - h) // 2 - 20)}")
        self.minsize(900, 600)

        self.ds = None
        self.bg = None               # BackgroundImage
        self._photo = None           # PhotoImage 참조 유지용
        self._bg_loading = None
        self._bg_queue = queue.Queue()   # 워커 스레드 -> 메인 스레드 결과 전달
        self.pos = 0                 # self.ds.order 상의 위치
        self.scale = 1.0
        self.cx = 0.0
        self.cy = 0.0
        self.changes_since_save = 0
        self.completed = False
        self._drag = None
        self._redraw_job = None
        self._peek_job = None
        self._last_idx = None
        self._advance_job = None     # 효과 켜짐: 라벨 후 잠시 뒤 다음으로 넘어가는 타이머
        # 검토 모드: {"kind", "queue"(order 상 위치들), "visited"}
        #   문제 검토는 여기에 "ordered": True — queue 가 id 순이 아니라 목록에 적힌 순서
        self.review = None
        self.relabel = False         # 다시 라벨링 모드: 원본 isNormal 은 두고 isNormal2 에 기록
        self.colors = dict(DEFAULT_COLORS)
        self.color_buttons = {}

        self._build_ui()
        self._bind_keys()
        self.after(100, self._poll_bg_queue)

        if initial_path:
            self.after(100, lambda: self.open_path(initial_path))
        else:
            self.after(100, self.open_dialog)

    # -- UI 구성 ------------------------------------------------------------ #
    def _build_ui(self):
        top = ttk.Frame(self, padding=(8, 6))
        top.pack(side="top", fill="x")

        ttk.Button(top, text="SHP 열기…", command=self.open_dialog).pack(side="left")
        ttk.Button(top, text="영상 열기…", command=self.open_image_dialog).pack(side="left", padx=(4, 0))
        ttk.Button(top, text="저장 (Ctrl+S)", command=self.save_now).pack(side="left", padx=(6, 12))

        self.progress = ttk.Progressbar(top, mode="determinate", length=130)
        self.progress.pack(side="left", padx=(0, 10))
        self.lbl_progress = ttk.Label(top, text="파일을 열어주세요.")
        ttk.Button(top, text="단축키 ?", width=9, command=self.show_help).pack(side="right")
        # 가장자리 허용오차 (옆 패널 공간 절약을 위해 툴바 오른쪽에)
        tolrow = ttk.Frame(top)
        tolrow.pack(side="right", padx=(0, 10))
        ttk.Label(tolrow, text="가장자리 허용오차(px)").pack(side="left")
        self.var_tol = tk.StringVar(value="0")
        ttk.Entry(tolrow, textvariable=self.var_tol, width=9).pack(side="left", padx=4)
        ttk.Button(tolrow, text="적용", width=5, command=self.apply_tolerance).pack(side="left")
        # 진행 문구는 오른쪽 위젯들을 다 배치한 뒤에 넣어야, 글이 길어도 버튼을 밀어내지 않고 자기가 잘린다
        self.lbl_progress.pack(side="left", fill="x", expand=True)

        body = ttk.Frame(self)
        body.pack(side="top", fill="both", expand=True)

        self.canvas = tk.Canvas(body, bg=COL_BG, highlightthickness=0)
        self.canvas.pack(side="left", fill="both", expand=True)
        self.canvas.bind("<Configure>", lambda e: self.schedule_redraw())
        self.canvas.bind("<ButtonPress-1>", self.on_press)
        self.canvas.bind("<B1-Motion>", self.on_drag)
        self.canvas.bind("<ButtonRelease-1>", self.on_release)
        self.canvas.bind("<MouseWheel>", self.on_wheel)

        # 옆 패널: 창이 낮아도 내용이 잘리지 않도록 세로 스크롤되는 캔버스 안에 넣는다
        # (내용이 다 보이면 스크롤바는 자동으로 숨김)
        self._side_outer = ttk.Frame(body, width=345)
        self._side_outer.pack(side="right", fill="y")
        self._side_outer.pack_propagate(False)
        self.side_canvas = tk.Canvas(self._side_outer, width=1, highlightthickness=0, borderwidth=0,
                                     yscrollincrement=40)
        self.side_vsb = ttk.Scrollbar(self._side_outer, orient="vertical", command=self.side_canvas.yview)
        self.side_canvas.configure(yscrollcommand=self.side_vsb.set)
        self.side_canvas.pack(side="left", fill="both", expand=True)
        side = ttk.Frame(self.side_canvas, padding=10)
        self._side_frame = side
        self._side_item = self.side_canvas.create_window((0, 0), window=side, anchor="nw")
        side.bind("<Configure>", self._side_layout)
        self.side_canvas.bind("<Configure>", self._side_layout)

        # 지금 열려 있는 SHP 번호와 항공영상 파일명
        self.lbl_files = ttk.Label(side, text="SHP —   ·   영상 —", font=("Segoe UI", 10, "bold"),
                                   foreground="#1a237e")
        self.lbl_files.pack(anchor="w", pady=(0, 2))
        self.lbl_title = ttk.Label(side, text="—", font=("Segoe UI", 13, "bold"))
        self.lbl_title.pack(anchor="w")
        self.lbl_info = ttk.Label(side, text="", justify="left")
        self.lbl_info.pack(anchor="w", pady=(4, 6))

        self.lbl_value = ttk.Label(side, text="현재 값: —", font=("Segoe UI", 11, "bold"))
        self.lbl_value.pack(anchor="w", pady=(0, 6))
        # 다시 라벨링 중에만 보이는 원본 라벨 표시
        self.lbl_orig = ttk.Label(side, text="", font=("Segoe UI", 10, "bold"))

        ttk.Button(side, text="Q :  비정상  abnormal  (0)", command=lambda: self.assign(0, advance=True)).pack(fill="x", pady=2)
        ttk.Button(side, text="W :  정상  normal  (1)", command=lambda: self.assign(1, advance=True)).pack(fill="x", pady=2)
        self.btn_e = ttk.Button(side, text="E :  애매함  ambiguous  (2)", command=lambda: self.assign(2, advance=True))
        self.btn_e.pack(fill="x", pady=2)
        # 다시 라벨링 / 문제 검토 중에만 보임: 원본 라벨을 그대로 확정하고 다음으로
        self.btn_keep = ttk.Button(side, text="S :  원본 라벨 유지", command=self.keep_original)
        ttk.Button(side, text="라벨 지우기 (U)", command=lambda: self.assign(None)).pack(fill="x", pady=(2, 6))

        nav = ttk.Frame(side)
        nav.pack(fill="x")
        ttk.Button(nav, text="◀ 이전 (A)", command=lambda: self.step(-1)).pack(side="left", expand=True, fill="x")
        ttk.Button(nav, text="(D) 다음 ▶", command=lambda: self.step(1)).pack(side="left", expand=True, fill="x")
        ttk.Button(side, text="다음 미분류로 (Tab)", command=self.goto_next_unlabeled).pack(fill="x", pady=(4, 6))

        # ---- 설정 탭: 레이어 / 색상 / 영상 보정 ------------------------------ #
        nb = ttk.Notebook(side)
        nb.pack(fill="x", pady=(4, 2))
        disp = ttk.Frame(nb, padding=(8, 6))
        colors = ttk.Frame(nb, padding=(8, 6))
        enh = ttk.Frame(nb, padding=(8, 6))
        fx = ttk.Frame(nb, padding=(8, 6))
        nb.add(disp, text=" 레이어 ")
        nb.add(colors, text=" 폴리곤 색 ")
        nb.add(enh, text=" 영상 보정 ")
        nb.add(fx, text=" 효과 ")
        # 탭을 누르면 ttk 가 탭 안의 위젯으로 포커스를 옮겨 Space/←→ 단축키를 가로채므로 지도 캔버스로 되돌린다
        nb.bind("<<NotebookTabChanged>>", lambda e: self._refocus())

        self.var_show_bg = tk.BooleanVar(value=True)
        ttk.Checkbutton(disp, text="항공영상 (아래 레이어)", variable=self.var_show_bg,
                        command=self.schedule_redraw).pack(anchor="w")
        # 폴리곤을 끄고 영상만 확인할 수 있게: 전체 레이어(H) / 현재 폴리곤만(R)
        self.var_show_polys = tk.BooleanVar(value=True)
        ttk.Checkbutton(disp, text="폴리곤 레이어 전체 (H)", variable=self.var_show_polys,
                        command=self.schedule_redraw).pack(anchor="w")
        self.var_show_cur = tk.BooleanVar(value=True)
        ttk.Checkbutton(disp, text="현재 폴리곤 (R 누르는 동안 숨김)", variable=self.var_show_cur,
                        command=self.schedule_redraw).pack(anchor="w")
        self.var_show_ctx = tk.BooleanVar(value=True)
        ttk.Checkbutton(disp, text="주변 폴리곤", variable=self.var_show_ctx,
                        command=self.schedule_redraw).pack(anchor="w")
        self.var_show_edge = tk.BooleanVar(value=False)
        ttk.Checkbutton(disp, text="가장자리 폴리곤 (제외 대상)", variable=self.var_show_edge,
                        command=self.schedule_redraw).pack(anchor="w")

        self.var_alpha = tk.IntVar(value=35)
        row = ttk.Frame(disp)
        row.pack(fill="x", pady=(6, 0))
        ttk.Label(row, text="채움 투명도").pack(side="left")
        self.lbl_alpha = ttk.Label(row, text="35 %", width=6, anchor="e")
        self.lbl_alpha.pack(side="right")
        ttk.Scale(disp, from_=0, to=100, variable=self.var_alpha, orient="horizontal",
                  command=lambda v: self._on_scale("alpha")).pack(fill="x")

        self.var_lw = tk.IntVar(value=2)
        row = ttk.Frame(disp)
        row.pack(fill="x", pady=(4, 0))
        ttk.Label(row, text="외곽선 두께").pack(side="left")
        self.lbl_lw = ttk.Label(row, text="2 px", width=6, anchor="e")
        self.lbl_lw.pack(side="right")
        ttk.Scale(disp, from_=0, to=8, variable=self.var_lw, orient="horizontal",
                  command=lambda v: self._on_scale("lw")).pack(fill="x")

        # 다음 폴리곤으로 넘어갈 때 자동 확대 크기: 폴리곤이 화면의 몇 % 를 차지하게 할지
        self.var_fit = tk.IntVar(value=85)
        row = ttk.Frame(disp)
        row.pack(fill="x", pady=(4, 0))
        ttk.Label(row, text="자동 확대 크기 (화면의 %)").pack(side="left")
        self.lbl_fit = ttk.Label(row, text="85 %", width=6, anchor="e")
        self.lbl_fit.pack(side="right")
        ttk.Scale(disp, from_=20, to=100, variable=self.var_fit, orient="horizontal",
                  command=lambda v: self._on_scale("fit")).pack(fill="x")

        # 검토 모드: 애매한 것만 / 모두 — id 순으로 하나씩 다시 라벨링
        self.btn_review = ttk.Button(disp, text="검토 시작…", command=self.toggle_review)
        self.btn_review.pack(fill="x", pady=(10, 0))

        # 다시 라벨링: 전체를 처음부터 다시 본다. 원본 isNormal 은 그대로 두고 isNormal2 에 기록
        self.btn_relabel = ttk.Button(disp, text="다시 라벨링하기", command=self.toggle_relabel)
        self.btn_relabel.pack(fill="x", pady=(4, 0))

        # 문제 검토: 문제 목록 파일(PROBLEM_LIST_FILE)에서 이 SHP 의 id 목록을 골라 적힌 순서대로 하나씩 본다
        self.btn_problem = ttk.Button(disp, text="문제 검토…", command=self.toggle_problem_review)
        self.btn_problem.pack(fill="x", pady=(4, 0))

        # id 검색: 입력한 id(없으면 FID) 의 폴리곤으로 이동
        srow = ttk.Frame(disp)
        srow.pack(fill="x", pady=(6, 0))
        ttk.Label(srow, text="id 검색").pack(side="left")
        self.var_find = tk.StringVar()
        ent = ttk.Entry(srow, textvariable=self.var_find, width=10)
        ent.pack(side="left", padx=4)
        ent.bind("<Return>", lambda e: self.goto_id())
        ttk.Button(srow, text="이동", width=5, command=self.goto_id).pack(side="left")

        ttk.Label(colors, text="클릭해서 변경", foreground="#555555").grid(
            row=3, column=0, columnspan=4, sticky="w", pady=(6, 0))
        for n, (key, label) in enumerate((("current", "현재 선택"), ("unlabeled", "미분류"),
                                          ("normal", "정상 (1)"), ("abnormal", "비정상 (0)"),
                                          ("ambiguous", "애매함 (2)"))):
            r, c = divmod(n, 2)
            sw_ = tk.Label(colors, width=3, bg=self.colors[key], relief="solid", bd=1, cursor="hand2")
            sw_.grid(row=r, column=c * 2, padx=(0, 4), pady=2)
            sw_.bind("<Button-1>", lambda e, k=key: self.pick_color(k))
            self.color_buttons[key] = sw_
            ttk.Label(colors, text=label).grid(row=r, column=c * 2 + 1, sticky="w", padx=(0, 10))
        ttk.Button(colors, text="기본색", width=6, command=self.reset_colors).grid(
            row=2, column=2, columnspan=2, sticky="e")

        # ---- 영상 보정: 원본 픽셀은 그대로, 보이는 방식만 바꾼다 (생성형 SR 아님) --- #
        self.var_enh_smooth = tk.BooleanVar(value=True)
        ttk.Checkbutton(enh, text="부드러운 확대 (Lanczos 보간)", variable=self.var_enh_smooth,
                        command=self.schedule_redraw).pack(anchor="w")
        self.var_enh_auto = tk.BooleanVar(value=False)
        ttk.Checkbutton(enh, text="자동 대비 (전체 영상 1~99% 스트레칭)", variable=self.var_enh_auto,
                        command=self.schedule_redraw).pack(anchor="w")

        self.var_enh_contrast = tk.IntVar(value=0)
        row = ttk.Frame(enh)
        row.pack(fill="x", pady=(6, 0))
        ttk.Label(row, text="대비").pack(side="left")
        self.lbl_contrast = ttk.Label(row, text="0", width=6, anchor="e")
        self.lbl_contrast.pack(side="right")
        ttk.Scale(enh, from_=0, to=100, variable=self.var_enh_contrast, orient="horizontal",
                  command=lambda v: self._on_scale("contrast")).pack(fill="x")

        self.var_enh_sharpen = tk.IntVar(value=0)
        row = ttk.Frame(enh)
        row.pack(fill="x", pady=(4, 0))
        ttk.Label(row, text="선명도 (언샤프 마스크)").pack(side="left")
        self.lbl_sharpen = ttk.Label(row, text="0", width=6, anchor="e")
        self.lbl_sharpen.pack(side="right")
        ttk.Scale(enh, from_=0, to=100, variable=self.var_enh_sharpen, orient="horizontal",
                  command=lambda v: self._on_scale("sharpen")).pack(fill="x")

        row = ttk.Frame(enh)
        row.pack(fill="x", pady=(6, 0))
        ttk.Label(row, text="원본 픽셀은 그대로, 보이는 방식만 바뀝니다.",
                  foreground="#555555").pack(side="left")
        ttk.Button(row, text="초기화", width=6, command=self.reset_enhance).pack(side="right")

        # ---- 효과 탭: 파티클 버스트 ----------------------------------------- #
        self.var_fx_particles = tk.BooleanVar(value=True)
        ttk.Checkbutton(fx, text="파티클 버스트 (라벨 찍을 때)", variable=self.var_fx_particles).pack(anchor="w")

        self.var_fx_delay = tk.IntVar(value=10)   # 0.1초 단위
        row = ttk.Frame(fx)
        row.pack(fill="x", pady=(8, 0))
        ttk.Label(row, text="다음 폴리곤으로 넘어가기까지").pack(side="left")
        self.lbl_fx_delay = ttk.Label(row, text="1.0 초", width=7, anchor="e")
        self.lbl_fx_delay.pack(side="right")
        ttk.Scale(fx, from_=0, to=30, variable=self.var_fx_delay, orient="horizontal",
                  command=lambda v: self._on_scale("fxdelay")).pack(fill="x")

        self.var_fx_count = tk.IntVar(value=40)
        row = ttk.Frame(fx)
        row.pack(fill="x", pady=(4, 0))
        ttk.Label(row, text="파티클 개수").pack(side="left")
        self.lbl_fx_count = ttk.Label(row, text="40 개", width=7, anchor="e")
        self.lbl_fx_count.pack(side="right")
        ttk.Scale(fx, from_=10, to=150, variable=self.var_fx_count, orient="horizontal",
                  command=lambda v: self._on_scale("fxcount")).pack(fill="x")

        ttk.Label(fx, text="켜면 라벨을 찍은 뒤 위 시간만큼 머물렀다가 다음 폴리곤으로 넘어갑니다. "
                           "끄면 바로 넘어갑니다.",
                  foreground="#555555", justify="left", wraplength=290).pack(anchor="w", pady=(8, 0))
        ttk.Button(fx, text="현재 폴리곤에 미리보기", command=self.preview_burst).pack(fill="x", pady=(6, 0))

        self.status = ttk.Label(self, text="", anchor="w", padding=(8, 4), relief="sunken")
        self.status.pack(side="bottom", fill="x")

        self.protocol("WM_DELETE_WINDOW", self.on_close)

    def _bind_keys(self):
        def guard(fn):
            # 허용오차 Entry 에 입력 중일 때는 단축키를 무시한다
            def handler(event):
                if isinstance(self.focus_get(), (ttk.Entry, tk.Entry)):
                    return None
                fn()
                return "break"
            return handler

        # Q 비정상(0) / W 정상(1) / E 애매함(2)  (숫자키 0/1/2 도 동일)
        for key in ("w", "W", "1"):
            self.bind(f"<Key-{key}>", guard(lambda: self.assign(1, advance=True)))
        for key in ("q", "Q", "0"):
            self.bind(f"<Key-{key}>", guard(lambda: self.assign(0, advance=True)))
        for key in ("e", "E", "2"):
            self.bind(f"<Key-{key}>", guard(lambda: self.assign(2, advance=True)))
        for key in ("u", "U"):
            self.bind(f"<Key-{key}>", guard(lambda: self.assign(None)))
        for key in ("f", "F"):
            self.bind(f"<Key-{key}>", guard(self.fit_current))
        for key in ("s", "S"):
            self.bind(f"<Key-{key}>", guard(self.keep_original))
        for key in ("h", "H"):
            self.bind(f"<Key-{key}>", guard(lambda: self._toggle(self.var_show_polys)))
        # R 을 누르고 있는 동안만 현재 폴리곤 숨김 (떼면 복원)
        for key in ("r", "R"):
            self.bind(f"<KeyPress-{key}>", guard(self._peek_press))
            self.bind(f"<KeyRelease-{key}>", guard(self._peek_release))
        # A 이전 / D 다음  (←→, Space 도 그대로)
        for key in ("a", "A", "<Left>"):
            self.bind(key if key.startswith("<") else f"<Key-{key}>", guard(lambda: self.step(-1)))
        for key in ("d", "D", "<Right>", "<space>"):
            self.bind(key if key.startswith("<") else f"<Key-{key}>", guard(lambda: self.step(1)))
        self.bind("<Tab>", guard(self.goto_next_unlabeled))
        self.bind("<Control-s>", lambda e: self.save_now())
        self.bind("<plus>", guard(lambda: self.zoom_at(None, 1.25)))
        self.bind("<equal>", guard(lambda: self.zoom_at(None, 1.25)))
        self.bind("<minus>", guard(lambda: self.zoom_at(None, 0.8)))
        # 옆 패널의 버튼/체크박스/슬라이더를 클릭한 뒤에도 단축키가 계속 지도에 가게 포커스를 되돌린다
        self.bind_all("<ButtonRelease-1>", self._refocus_after_click, add="+")
        # 옆 패널 위에서 휠을 굴리면 패널 스크롤
        self.bind_all("<MouseWheel>", self._on_side_wheel, add="+")

    # -- 옆 패널 스크롤 / 포커스 ------------------------------------------------ #
    def _side_layout(self, event=None):
        c = self.side_canvas
        width, height = c.winfo_width(), c.winfo_height()
        need = self._side_frame.winfo_reqheight()
        c.itemconfigure(self._side_item, width=width)
        # 긴 제목 / 분류 이름은 패널 폭에서 줄바꿈 (폭이 바뀔 때만 다시 설정)
        wrap = max(120, width - 30)
        if wrap != getattr(self, "_side_wrap", None):
            self._side_wrap = wrap
            self.lbl_title.configure(wraplength=wrap)
            self.lbl_info.configure(wraplength=wrap)
        c.configure(scrollregion=(0, 0, width, max(need, height)))
        if need > height:
            if not self.side_vsb.winfo_ismapped():
                self.side_vsb.pack(side="right", fill="y", before=c)
        elif self.side_vsb.winfo_ismapped():
            self.side_vsb.pack_forget()
            c.yview_moveto(0)

    def _in_side_panel(self, x_root, y_root):
        w = self.winfo_containing(x_root, y_root)
        while w is not None:
            if w is self._side_outer:
                return True
            w = w.master
        return False

    def _on_side_wheel(self, event):
        if self.side_vsb.winfo_ismapped() and self._in_side_panel(event.x_root, event.y_root):
            self.side_canvas.yview_scroll(-1 if event.delta > 0 else 1, "units")

    def _refocus(self):
        # 모달 대화상자나 허용오차 입력칸이 포커스를 갖고 있으면 건드리지 않는다
        try:
            f = self.focus_get()
        except (KeyError, tk.TclError):
            return
        if f is None or f.winfo_toplevel() is not self or isinstance(f, (ttk.Entry, tk.Entry)):
            return
        self.canvas.focus_set()

    def _refocus_after_click(self, event):
        w = event.widget
        if isinstance(w, tk.Misc) and w.winfo_toplevel() is self:
            self.after_idle(self._refocus)

    # -- 표시 설정 ---------------------------------------------------------- #
    def show_help(self):
        messagebox.showinfo("단축키", HELP_TEXT, parent=self)
        self.canvas.focus_set()

    def _toggle(self, var):
        var.set(not var.get())
        self.schedule_redraw()

    def _peek_press(self):
        # 키 자동반복으로 press 가 연달아 와도 한 번만 숨기고, 예약된 복원은 취소
        if self._peek_job is not None:
            self.after_cancel(self._peek_job)
            self._peek_job = None
        if self.var_show_cur.get():
            self.var_show_cur.set(False)
            self.schedule_redraw()

    def _peek_release(self):
        # 자동반복 중 release/press 가 번갈아 오는 환경을 위해 살짝 늦춰서 복원
        if self._peek_job is not None:
            self.after_cancel(self._peek_job)
        self._peek_job = self.after(60, self._peek_restore)

    def _peek_restore(self):
        self._peek_job = None
        if not self.var_show_cur.get():
            self.var_show_cur.set(True)
            self.schedule_redraw()

    def _on_scale(self, which):
        if which == "alpha":
            self.lbl_alpha.config(text=f"{int(self.var_alpha.get())} %")
        elif which == "lw":
            self.lbl_lw.config(text=f"{int(self.var_lw.get())} px")
        elif which == "contrast":
            self.lbl_contrast.config(text=f"{int(self.var_enh_contrast.get())}")
        elif which == "sharpen":
            self.lbl_sharpen.config(text=f"{int(self.var_enh_sharpen.get())}")
        elif which == "fit":
            self.lbl_fit.config(text=f"{int(self.var_fit.get())} %")
            self.fit_current()   # 바꾼 크기를 바로 보여준다
            return
        elif which == "fxdelay":
            self.lbl_fx_delay.config(text=f"{int(self.var_fx_delay.get()) / 10:.1f} 초")
            return
        elif which == "fxcount":
            self.lbl_fx_count.config(text=f"{int(self.var_fx_count.get())} 개")
            return
        self.schedule_redraw()

    def enhance_opts(self):
        return {
            "smooth": bool(self.var_enh_smooth.get()),
            "autocontrast": bool(self.var_enh_auto.get()),
            "contrast": int(self.var_enh_contrast.get()),
            "sharpen": int(self.var_enh_sharpen.get()),
        }

    def reset_enhance(self):
        self.var_enh_smooth.set(True)
        self.var_enh_auto.set(False)
        self.var_enh_contrast.set(0)
        self.var_enh_sharpen.set(0)
        self.lbl_contrast.config(text="0")
        self.lbl_sharpen.config(text="0")
        self.schedule_redraw()

    def pick_color(self, key):
        _, hexcol = colorchooser.askcolor(color=self.colors[key], title="색 선택", parent=self)
        if hexcol:
            self.colors[key] = hexcol
            self.color_buttons[key].config(bg=hexcol)
            self.schedule_redraw()
        self.canvas.focus_set()

    def reset_colors(self):
        self.colors = dict(DEFAULT_COLORS)
        for key, btn in self.color_buttons.items():
            btn.config(bg=self.colors[key])
        self.schedule_redraw()

    # -- 파일 --------------------------------------------------------------- #
    def open_dialog(self):
        path = filedialog.askopenfilename(
            title="shapefile 선택 (.shp)",
            filetypes=[("Shapefile", "*.shp"), ("모든 파일", "*.*")],
        )
        if path:
            self.open_path(path)

    def open_path(self, path):
        if self.ds is not None and self.ds.dirty:
            if not self.confirm_discard():
                return
        try:
            ds = Dataset(path)
        except Exception as exc:  # noqa: BLE001 - 사용자에게 그대로 보여준다
            messagebox.showerror("열기 실패", f"{path}\n\n{exc}")
            return

        self.ds = ds
        self.bg = None
        self.completed = False
        self.changes_since_save = 0
        self.review = None
        self.relabel = False         # 새 파일은 항상 원본 isNormal 부터
        self._set_relabel_ui(False)
        self._cancel_pending_advance()
        self.canvas.delete("fx")
        self.var_tol.set(f"{ds.tolerance:g}")
        self.title(f"폴리곤 라벨러 - {os.path.basename(path)}")
        self._update_files_label()

        pos = ds.first_unlabeled_pos()
        self.pos = 0 if pos is None else pos
        self.fit_current()

        n_edge = len(ds.shapes) - len(ds.order)
        created = "isNormal 필드를 새로 만들었습니다." if ds.field_created else "기존 isNormal 필드를 사용합니다(값 유지)."
        self.set_status(
            f"{len(ds.shapes)}개 폴리곤 로드 · 가장자리 제외 {n_edge}개 · 대상 {len(ds.order)}개 · "
            f"인코딩 {ds.encoding} · {created}"
        )
        self.update_view()

        if not ds.order:
            messagebox.showwarning("대상 없음", "가장자리에 닿지 않은 폴리곤이 없습니다.\n허용오차를 줄여보세요.")

        img = find_image_for(ds.path)
        if img:
            self.load_image_async(img)
        else:
            self.set_status(self.status.cget("text") + "  ·  영상 없음 ('영상 열기…'로 선택)")

    def open_image_dialog(self):
        if self.ds is None:
            messagebox.showinfo("영상", "먼저 SHP 파일을 열어주세요.")
            return
        path = filedialog.askopenfilename(
            title="배경 영상 선택",
            filetypes=[("영상", "*.tif *.tiff *.png *.jpg *.jpeg"), ("모든 파일", "*.*")],
        )
        if path:
            self.load_image_async(path)

    def load_image_async(self, path):
        if self._bg_loading:
            return
        self._bg_loading = path
        self._update_files_label()
        self.set_status(f"영상 로딩 중… {os.path.basename(path)}  (수 초 걸릴 수 있습니다)")
        ds = self.ds

        def work():
            # Tk 는 메인 스레드에서만 만져야 하므로 결과는 큐로 넘긴다
            try:
                bg = BackgroundImage(path)
                err = None
            except Exception as exc:  # noqa: BLE001
                bg, err = None, exc
            self._bg_queue.put((ds, bg, err))

        threading.Thread(target=work, daemon=True).start()

    def _poll_bg_queue(self):
        try:
            while True:
                ds, bg, err = self._bg_queue.get_nowait()
                self._image_loaded(ds, bg, err)
        except queue.Empty:
            pass
        self.after(100, self._poll_bg_queue)

    def _image_loaded(self, ds, bg, err):
        self._bg_loading = None
        if ds is not self.ds:
            return  # 로딩 중에 다른 SHP 를 열었음
        if err is not None or bg is None:
            self.set_status(f"영상 로딩 실패: {err}")
            return
        self.bg = bg
        self._update_files_label()
        # 이미지 경계를 영상 크기로 확정하고 가장자리 폴리곤을 다시 계산
        cur = self.current_index()
        ds.set_extent(0.0, -float(bg.height), float(bg.width), 0.0)
        self.completed = False
        self.review = None   # order 가 바뀌므로 검토 목록은 무효
        if cur is not None and cur in ds.order:
            self.pos = ds.order.index(cur)
        n_edge = len(ds.shapes) - len(ds.order)
        self.set_status(
            f"영상 로드: {os.path.basename(bg.path)} ({bg.width}×{bg.height}) · "
            f"가장자리 제외 {n_edge}개 · 대상 {len(ds.order)}개"
        )
        self.update_view()

    def confirm_discard(self):
        ans = messagebox.askyesnocancel("저장", "저장하지 않은 변경이 있습니다. 저장할까요?")
        if ans is None:
            return False
        if ans:
            return self.save_now()
        return True

    def save_now(self):
        if self.ds is None:
            return True
        try:
            self.ds.save()
        except Exception as exc:  # noqa: BLE001
            messagebox.showerror("저장 실패", str(exc))
            return False
        self.changes_since_save = 0
        self.set_status(f"저장됨: {self.ds.path}  (원본 백업: {os.path.basename(self.ds.base)}.bak.shp)")
        return True

    def on_close(self):
        if self.ds is not None and self.ds.dirty:
            if not self.confirm_discard():
                return
        self.destroy()

    # -- 라벨링 ------------------------------------------------------------- #
    def current_index(self):
        if self.ds is None or not self.ds.order:
            return None
        self.pos = max(0, min(self.pos, len(self.ds.order) - 1))
        return self.ds.order[self.pos]

    def assign(self, value, advance=False):
        idx = self.current_index()
        if idx is None:
            return
        self._cancel_pending_advance()
        self.ds.set_label(idx, value)
        if value is None:
            self.completed = False
        self.changes_since_save += 1
        if self.changes_since_save >= AUTOSAVE_EVERY:
            self.save_now()

        fx = value is not None and bool(self.var_fx_particles.get())
        if fx:
            self.burst_at(idx, LABEL_COLOR_KEYS[value])
        if advance and value is not None:
            if fx:
                # 효과가 켜져 있으면 터지는 걸 보여준 뒤 넘어간다 (그 사이 다른 조작을 하면 취소)
                self.update_view()
                delay_ms = max(0, int(self.var_fx_delay.get())) * 100
                self._advance_job = self.after(delay_ms, self._advance_after_label)
                return
            self._advance_after_label()
            return
        self.update_view()
        self.check_complete()

    def _advance_after_label(self):
        """라벨을 찍은 뒤 다음 폴리곤으로 (검토 모드면 검토 목록의 다음 항목으로)."""
        self._advance_job = None
        if self.ds is None or not self.ds.order:
            return
        if self.review:
            self._review_advance()
            return
        nxt = self.next_unlabeled_pos(after=self.pos)
        if nxt is not None:
            self.pos = nxt
            self.fit_current()
        self.update_view()
        self.check_complete()

    def _cancel_pending_advance(self):
        if self._advance_job is not None:
            self.after_cancel(self._advance_job)
            self._advance_job = None

    # -- 효과: 파티클 버스트 (캔버스 도형만 움직이므로 영상은 다시 그리지 않는다) -------- #
    def burst_at(self, idx, color_key):
        bb = self.ds.bboxes[idx]
        if bb is None:
            return
        n = max(5, int(self.var_fx_count.get()))
        rings = [[self.to_screen(p[0], p[1]) for p in ring] for ring in iter_rings(self.ds.shapes[idx])]
        starts = sample_outline(rings, n)
        if not starts:
            return
        cx, cy = self.to_screen((bb[0] + bb[2]) / 2.0, (bb[1] + bb[3]) / 2.0)
        base = self.colors[color_key]
        light = lighten(base, 0.55)
        rng = random.Random()
        parts = []   # [item, x, y, vx, vy, r0]
        for x, y in starts:
            ang = math.atan2(y - cy, x - cx) + rng.uniform(-0.7, 0.7)
            speed = rng.uniform(150, 450)
            r = rng.uniform(2.5, 6.0)
            col = base if rng.random() < 0.65 else light
            item = self.canvas.create_oval(x - r, y - r, x + r, y + r, fill=col, outline="", tags="fx")
            parts.append([item, x, y, math.cos(ang) * speed, math.sin(ang) * speed, r])
        t0 = time.perf_counter()
        last = [t0]

        def tick():
            now = time.perf_counter()
            dt = min(0.05, now - last[0])
            last[0] = now
            t = (now - t0) / FX_DURATION
            if t >= 1.0 or not self.winfo_exists():
                for p in parts:
                    self.canvas.delete(p[0])
                return
            drag = math.exp(-2.2 * dt)
            k = 1.0 - t * t          # 크기: 처음엔 유지하다 끝에서 빠르게 사라짐
            for p in parts:
                p[3] *= drag
                p[4] *= drag
                p[1] += p[3] * dt
                p[2] += p[4] * dt
                r = p[5] * k
                self.canvas.coords(p[0], p[1] - r, p[2] - r, p[1] + r, p[2] + r)
            self.after(16, tick)

        tick()

    def preview_burst(self):
        idx = self.current_index()
        if idx is not None:
            self.burst_at(idx, "current")
        self.canvas.focus_set()

    def next_unlabeled_pos(self, after):
        n = len(self.ds.order)
        for step in range(1, n + 1):
            pos = (after + step) % n
            if not self.ds.is_labeled(self.ds.order[pos]):
                return pos
        return None

    def goto(self, pos):
        if self.ds is None or not self.ds.order:
            return
        self._cancel_pending_advance()
        self.pos = max(0, min(pos, len(self.ds.order) - 1))
        self.fit_current()
        self.update_view()

    def goto_next_unlabeled(self):
        if self.ds is None or not self.ds.order:
            return
        self._cancel_pending_advance()
        if self.review:
            self.step(1)
            return
        nxt = self.next_unlabeled_pos(after=self.pos)
        if nxt is None:
            self.check_complete()
            return
        self.pos = nxt
        self.fit_current()
        self.update_view()

    # -- 검토 모드 ---------------------------------------------------------- #
    def step(self, delta):
        """이전/다음. 검토 모드에서는 검토 목록 안에서만 움직인다.
        현재 위치가 목록 밖(지도 클릭으로 고른 폴리곤)이면 그 위치 기준으로 바로 다음/이전 항목으로 간다."""
        if self.ds is None or not self.ds.order:
            return
        self._cancel_pending_advance()
        if not self.review:
            self.goto(self.pos + delta)
            return
        q = self.review["queue"]
        if self.review.get("ordered"):
            # 문제 검토: 목록에 적힌 순서대로. 목록 밖을 보는 중이면 A = 보던 항목, D = 그 다음
            rv = self.review
            j = rv["index"].get(self.pos)
            if j is None:
                j = rv["i"] + 1 if delta > 0 else rv["i"]
            else:
                j += delta
                if j >= len(q):
                    self._review_advance()   # 끝에서 D: 안 본 항목이 남았으면 거기로, 다 봤으면 완료
                    return
            self.pos = q[max(0, min(j, len(q) - 1))]
            self.fit_current()
            self.update_view()
            return
        if delta > 0:
            j = min(bisect.bisect_right(q, self.pos), len(q) - 1)
        else:
            j = max(bisect.bisect_left(q, self.pos) - 1, 0)
        self.pos = q[j]
        self.fit_current()
        self.update_view()

    def goto_id(self):
        """id 검색칸의 값으로 폴리곤을 찾아 이동. 검토 모드 중이어도 동작한다(목록 밖 이동으로 취급)."""
        if self.ds is None:
            return
        text = self.var_find.get().strip()
        try:
            value = int(text)
        except ValueError:
            messagebox.showerror("id 검색", "정수 id 를 입력하세요.", parent=self)
            return
        idx = self.ds.find_by_id(value)
        if idx is None:
            messagebox.showinfo("id 검색", f"id {value} 인 폴리곤이 없습니다.", parent=self)
            return
        self._cancel_pending_advance()
        if idx in self.ds.order:
            self.pos = self.ds.order.index(idx)
            self.fit_current()
            self.update_view()
            self.set_status(f"id {value} → FID {idx} 로 이동")
        else:
            # 가장자리 폴리곤: 검토 대상이 아니라 선택은 안 되지만 위치는 보여준다
            bb = self.ds.bboxes[idx]
            if bb is not None:
                self.var_show_edge.set(True)
                pct = max(10, min(int(self.var_fit.get()), 100))
                self.fit_bbox(bb, margin=90.0 / pct)
            self.set_status(f"id {value} (FID {idx}) 는 가장자리 폴리곤이라 검토 대상에서 제외됨 — 위치만 표시")
        self.canvas.focus_set()

    # -- 다시 라벨링 ---------------------------------------------------------- #
    def toggle_relabel(self):
        if self.relabel:
            self.end_relabel()
        else:
            self.start_relabel()

    def start_relabel(self):
        """원본 isNormal 은 그대로 두고, isNormal2 에 전체를 id 순으로 다시 라벨링한다.
        isNormal2 가 이미 있으면 이어서 (첫 빈 칸부터) 한다."""
        if self.ds is None or not self.ds.order:
            return
        self._cancel_pending_advance()
        self.review = None   # 검토 목록은 원본 필드 기준이었으므로 무효
        index, created = self.ds.ensure_field(RELABEL_FIELD)
        self.ds.set_active_field(index)
        self.relabel = True
        self.completed = False
        self._set_relabel_ui(True)

        pos = self.ds.first_unlabeled_pos()
        self.pos = 0 if pos is None else pos
        self.fit_current()
        self.update_view()
        total = len(self.ds.order)
        done = total - self.ds.counts()[3]
        how = "새로 시작" if created or done == 0 else f"이어서 ({done}/{total} 완료된 상태)"
        self.set_status(
            f"다시 라벨링 {how} · 원본 {FIELD_NAME} 은 그대로, 새 라벨은 {RELABEL_FIELD} 에 기록 · "
            "S = 원본 라벨 유지"
        )
        self.canvas.focus_set()

    def end_relabel(self):
        self._cancel_pending_advance()
        self.review = None
        self.relabel = False
        self.completed = False
        if self.ds is not None:
            self.ds.set_active_field(self.ds.orig_index)
        self._set_relabel_ui(False)
        self.update_view()
        self.set_status(f"다시 라벨링 종료 · 다시 {FIELD_NAME} 를 보여줍니다 ({RELABEL_FIELD} 값은 그대로 남아 있음)")
        self.canvas.focus_set()

    def _set_relabel_ui(self, on):
        # S 버튼은 문제 검토 중에도 보이므로 update_view 에서 따로 처리한다
        if on:
            self.lbl_orig.pack(anchor="w", pady=(0, 6), after=self.lbl_value)
        else:
            self.lbl_orig.pack_forget()

    def keep_original(self):
        """(다시 라벨링 / 문제 검토 중) 원본 라벨을 그대로 확정하고 다음으로.
        다시 라벨링이 아닐 때는 원본 필드가 곧 지금 필드이므로 '지금 라벨 그대로 두고 다음' 과 같다."""
        if not (self.relabel or self._problem_review_on()):
            return
        idx = self.current_index()
        if idx is None:
            return
        v = self.ds.orig_label(idx)
        if v not in LABEL_NAMES:
            self.set_status("원본 라벨이 없는 폴리곤입니다 — Q / W / E 로 직접 라벨하세요")
            return
        self.assign(v, advance=True)

    # -- 검토 모드 ---------------------------------------------------------- #
    def toggle_review(self):
        if self.review and not self._problem_review_on():
            self.end_review()
        else:
            self.start_review()   # 문제 검토 중이면 그걸 끝내고 일반 검토로 바꾼다

    def start_review(self):
        if self.ds is None or not self.ds.order:
            return
        self._cancel_pending_advance()
        # order 는 FID 오름차순이므로 order 상의 위치 목록이 곧 id 순
        def ambiguous_positions():
            return [p for p, idx in enumerate(self.ds.order) if self.ds.label(idx) == 2]

        kind = self._ask_review_kind(len(ambiguous_positions()), len(self.ds.order))
        if kind is None:
            self.canvas.focus_set()
            return
        # 대화상자가 떠 있는 동안 영상 로드가 끝나 order 가 바뀌었을 수 있으므로 목록은 지금 다시 만든다
        queue = ambiguous_positions() if kind == "ambiguous" else list(range(len(self.ds.order)))
        if not queue:
            messagebox.showinfo("검토", "애매함(2)으로 표시된 폴리곤이 없습니다.", parent=self)
            return
        self.review = {"kind": kind, "queue": queue, "visited": set()}
        self.pos = queue[0]
        self.fit_current()
        self.update_view()
        self.set_status(f"검토 시작: {'애매한 것만' if kind == 'ambiguous' else '모두'} {len(queue)}개 · id 순")
        self.canvas.focus_set()

    def end_review(self, finished=False):
        rv = self.review
        self.review = None
        if rv is not None and finished:
            ok = self.save_now()
            saved = f"저장됨:\n{self.ds.path}" if ok else "※ 저장에 실패했습니다."
            if rv.get("ordered"):
                title = "문제 검토 완료!"
                body = f"문제 검토 완료!  ({rv['title']} {len(rv['queue'])}개)\n\n{self._problem_summary(rv)}\n\n"
            else:
                title = "검토 완료!"
                amb_left = sum(1 for idx in self.ds.order if self.ds.label(idx) == 2)
                body = f"검토 완료!  ({len(rv['queue'])}개)\n\n남은 애매함(2): {amb_left}개\n\n"
            messagebox.showinfo(title, body + saved, parent=self)
        elif rv is not None and rv.get("ordered"):
            self.set_status(f"문제 검토 종료 · {self._problem_summary(rv).splitlines()[0]}")
        self.update_view()
        self.canvas.focus_set()

    # -- 문제 검토 (문제 목록 파일의 id 를 적힌 순서대로) ----------------------- #
    def _problem_review_on(self):
        return bool(self.review) and bool(self.review.get("ordered"))

    def toggle_problem_review(self):
        if self._problem_review_on():
            self.end_review()
        else:
            self.start_problem_review()

    def start_problem_review(self):
        """문제 목록 파일에서 지금 연 SHP 번호의 목록을 골라 적힌 순서 그대로 하나씩 보여준다.
        목록 파일은 누를 때마다 다시 읽으므로, 툴을 켠 채로 목록을 고쳐도 된다."""
        if self.ds is None or not self.ds.order:
            return
        self._cancel_pending_advance()
        stem = os.path.splitext(os.path.basename(self.ds.path))[0]
        try:
            lists = load_problem_lists(PROBLEM_LIST_FILE)
        except OSError as exc:
            messagebox.showerror("문제 검토", f"문제 목록 파일을 열 수 없습니다.\n\n{PROBLEM_LIST_FILE}\n\n{exc}",
                                 parent=self)
            self.canvas.focus_set()
            return
        groups = [(name, ids) for name, ids in lists.get(stem.lower(), []) if ids]
        if not groups:
            messagebox.showinfo(
                "문제 검토",
                f"SHP {stem} 의 문제 목록이 없습니다.\n\n아래 파일에 '{stem} · 분류 이름' 줄과 id 들을 추가하세요.\n"
                f"{PROBLEM_LIST_FILE}",
                parent=self,
            )
            self.canvas.focus_set()
            return

        options = [(f"{name}   ({len(ids)}개)", True) for name, ids in groups]
        if len(groups) > 1:
            steps = " → ".join(str(k + 1) for k in range(len(groups)))
            options.append((f"모두 ({steps} 차례로)   ({sum(len(ids) for _, ids in groups)}개)", True))
        field = self.ds.fields[self.ds.field_index][0]
        choice = self._ask_choice(
            "문제 검토",
            f"SHP {stem} · 어느 목록을 볼까요?\n"
            f"목록에 적힌 순서대로 하나씩 보여주고, 라벨은 {field} 에 기록합니다.",
            options,
        )
        if choice is None:
            self.canvas.focus_set()
            return
        picked = groups if choice == len(groups) else [groups[choice]]

        # 대화상자가 떠 있는 동안 영상 로드로 order 가 바뀌었을 수 있으므로 위치는 지금 계산한다
        id_to_fid = self.ds.index_by_id()
        pos_of = {idx: p for p, idx in enumerate(self.ds.order)}
        queue, ids, cats, missing, edge, seen = [], [], [], [], [], set()
        for name, id_list in picked:
            for v in id_list:
                fid = id_to_fid.get(v)
                if fid is None:
                    missing.append(v)
                    continue
                p = pos_of.get(fid)
                if p is None:
                    edge.append(v)          # 가장자리 폴리곤: 라벨링 대상이 아님
                    continue
                if p in seen:
                    continue                # '모두' 에서 두 목록에 같은 id 가 있으면 한 번만
                seen.add(p)
                queue.append(p)
                ids.append(v)
                cats.append(name)           # 옆 패널에 보여줄 분류 이름 (괄호 설명까지)
        if not queue:
            messagebox.showinfo("문제 검토", "목록의 id 가 모두 가장자리이거나 이 SHP 에 없습니다.", parent=self)
            self.canvas.focus_set()
            return

        title = "모두" if len(picked) > 1 else picked[0][0].split(" (")[0]
        self.review = {
            "kind": "problem", "ordered": True, "title": title, "field": field,
            "queue": queue, "ids": ids, "cats": cats,
            "index": {p: j for j, p in enumerate(queue)},
            "i": 0, "visited": set(),
            # 비교 기준 = 원본 isNormal (다시 라벨링이 아니면 지금 필드가 곧 원본이므로 시작 시점 값)
            "base": {p: self.ds.orig_label(self.ds.order[p]) for p in queue},
        }
        self.pos = queue[0]
        self.fit_current()
        self.update_view()

        def few(values):
            return ", ".join(map(str, values[:8])) + (" …" if len(values) > 8 else "")
        msg = f"문제 검토 시작: {title} {len(queue)}개 · 목록 순서대로 · S = 원본 라벨 유지 · 기록: {field}"
        if edge:
            msg += f" · 가장자리라 제외 {len(edge)}개 (id {few(edge)})"
        if missing:
            msg += f" · 이 SHP 에 없는 id {len(missing)}개 (id {few(missing)})"
        self.set_status(msg)
        self.canvas.focus_set()

    def _problem_summary(self, rv):
        """문제 검토 결과 요약: 원본 라벨에서 바뀐 개수와 어떻게 바뀌었는지."""
        moves = {}
        seen = 0
        for p in rv["queue"]:
            if p not in rv["visited"]:
                continue
            seen += 1
            before, after = rv["base"][p], self.ds.label(self.ds.order[p])
            if after is not None and after != before:
                key = f"{SHORT_LABEL.get(before, before)} → {SHORT_LABEL.get(after, after)}"
                moves[key] = moves.get(key, 0) + 1
        lines = [f"본 것 {seen}/{len(rv['queue'])}개 중 원본 라벨에서 바뀐 것: {sum(moves.values())}개   ({rv['field']})"]
        lines += [f"    {k}: {n}개" for k, n in sorted(moves.items(), key=lambda kv: -kv[1])]
        return "\n".join(lines)

    def _review_advance(self):
        """검토 모드에서 라벨을 찍은 뒤 다음 항목으로.
        현재 위치 다음 항목이 없으면 아직 한 번도 안 보여준 항목부터 마저 돌고, 전부 봤을 때만 검토 완료."""
        rv = self.review
        q = rv["queue"]
        if rv.get("ordered"):
            # 문제 검토: 목록상 다음 항목 (목록 밖에서 라벨했으면 마지막으로 보던 항목의 다음)
            j = rv["index"].get(self.pos, rv["i"]) + 1
        else:
            j = bisect.bisect_right(q, self.pos)
        if j >= len(q):
            pending = [p for p in q if p not in rv["visited"]]
            if not pending:
                self.end_review(finished=True)
                return
            j = q.index(pending[0])
        self.pos = q[j]
        self.fit_current()
        self.update_view()

    def _ask_review_kind(self, n_amb, n_all):
        """'애매한 것만' / '모두' 선택 대화상자. 취소하면 None."""
        c = self._ask_choice(
            "검토 시작",
            "무엇을 검토할까요?   (id 순서대로 하나씩 다시 라벨링합니다)",
            [(f"애매한 것만 보기   ({n_amb}개)", n_amb > 0), (f"모두 검토하기   ({n_all}개)", True)],
        )
        return None if c is None else ("ambiguous", "all")[c]

    def _ask_choice(self, title, prompt, options):
        """options = [(글자, 누를 수 있는지), ...] 중 하나를 고르는 대화상자. 숫자키 1~9 도 된다.
        고른 번호(0부터)를 돌려주고, 취소하면 None."""
        dlg = tk.Toplevel(self)
        dlg.title(title)
        dlg.transient(self)
        dlg.resizable(False, False)
        result = {"choice": None}

        def pick(k):
            if options[k][1]:
                result["choice"] = k
                dlg.destroy()

        frm = ttk.Frame(dlg, padding=16)
        frm.pack(fill="both", expand=True)
        ttk.Label(frm, text=prompt, justify="left").pack(anchor="w", pady=(0, 10))
        for k, (text, enabled) in enumerate(options):
            b = ttk.Button(frm, text=f"{k + 1})  {text}", command=lambda k=k: pick(k))
            b.pack(fill="x", pady=2)
            if not enabled:
                b.state(["disabled"])
            if k < 9:
                dlg.bind(f"<Key-{k + 1}>", lambda e, k=k: pick(k))
        ttk.Button(frm, text="취소", command=dlg.destroy).pack(fill="x", pady=(8, 0))
        dlg.bind("<Escape>", lambda e: dlg.destroy())

        dlg.update_idletasks()
        x = self.winfo_rootx() + (self.winfo_width() - dlg.winfo_width()) // 2
        y = self.winfo_rooty() + (self.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(0, x)}+{max(0, y)}")
        dlg.grab_set()
        dlg.focus_set()
        self.wait_window(dlg)
        return result["choice"]

    def check_complete(self):
        if self.ds is None or not self.ds.order or self.completed:
            return
        normal, abnormal, ambiguous, unlabeled = self.ds.counts()
        if unlabeled:
            return
        self.completed = True
        ok = self.save_now()
        if self.relabel:
            what = f"다시 라벨링 완료 ({len(self.ds.order)}개)  →  {RELABEL_FIELD}"
            extra = f"원본과 달라진 것: {self.ds.changed_count()}개   (원본 {FIELD_NAME} 은 그대로)\n\n"
        else:
            what = f"모든 폴리곤 라벨링 완료 ({len(self.ds.order)}개)"
            extra = "\n"
        messagebox.showinfo(
            "Complete!",
            "Complete!\n\n"
            f"{what}\n"
            f"정상(1): {normal}   비정상(0): {abnormal}   애매함(2): {ambiguous}\n"
            + extra
            + (f"저장됨:\n{self.ds.path}" if ok else "※ 저장에 실패했습니다."),
        )

    # -- 뷰 ----------------------------------------------------------------- #
    def canvas_size(self):
        w = max(self.canvas.winfo_width(), 10)
        h = max(self.canvas.winfo_height(), 10)
        return w, h

    def to_screen(self, x, y):
        w, h = self.canvas_size()
        return (x - self.cx) * self.scale + w / 2.0, h / 2.0 - (y - self.cy) * self.scale

    def to_map(self, sx, sy):
        w, h = self.canvas_size()
        return (sx - w / 2.0) / self.scale + self.cx, self.cy - (sy - h / 2.0) / self.scale

    def fit_bbox(self, bbox, margin=1.0):
        w, h = self.canvas_size()
        bw = max(bbox[2] - bbox[0], 1e-9) * margin
        bh = max(bbox[3] - bbox[1], 1e-9) * margin
        self.cx = (bbox[0] + bbox[2]) / 2.0
        self.cy = (bbox[1] + bbox[3]) / 2.0
        self.scale = max(1e-4, min(min(w / bw, h / bh) * 0.9, 200.0))
        self.schedule_redraw()

    def fit_current(self):
        idx = self.current_index()
        if idx is None:
            if self.ds is not None:
                self.fit_bbox(self.ds.extent)
            return
        bb = self.ds.bboxes[idx]
        if bb is None:
            return
        # 폴리곤이 화면의 var_fit % 를 차지하도록 (전체가 보이는 한도 안에서 크게)
        pct = max(10, min(int(self.var_fit.get()), 100))
        self.fit_bbox(bb, margin=90.0 / pct)

    def zoom_at(self, event, factor):
        if self.ds is None:
            return
        w, h = self.canvas_size()
        if event is None:
            sx, sy = w / 2.0, h / 2.0
        else:
            sx, sy = event.x, event.y
        mx, my = self.to_map(sx, sy)
        self.scale = max(1e-4, min(self.scale * factor, 200.0))
        # 커서 아래 지점이 그대로 유지되도록 중심 보정
        self.cx = mx - (sx - w / 2.0) / self.scale
        self.cy = my + (sy - h / 2.0) / self.scale
        self.schedule_redraw()

    def on_wheel(self, event):
        # (Windows 는 휠 이벤트를 포커스 위젯에 보내므로) 포인터가 지도 위에 있을 때만 확대/축소
        if self.winfo_containing(event.x_root, event.y_root) is not self.canvas:
            return
        self.zoom_at(event, 1.2 if event.delta > 0 else 1 / 1.2)

    def on_press(self, event):
        self.canvas.focus_set()
        self._drag = (event.x, event.y, self.cx, self.cy, False)

    def on_drag(self, event):
        if not self._drag:
            return
        x0, y0, cx0, cy0, moved = self._drag
        dx, dy = event.x - x0, event.y - y0
        moved = moved or abs(dx) > 3 or abs(dy) > 3
        self._drag = (x0, y0, cx0, cy0, moved)
        if moved:
            self.cx = cx0 - dx / self.scale
            self.cy = cy0 + dy / self.scale
            self.schedule_redraw()

    def on_release(self, event):
        drag = self._drag
        self._drag = None
        if not drag or drag[4] or self.ds is None:
            return
        mx, my = self.to_map(event.x, event.y)
        for pos, idx in enumerate(self.ds.order):
            bb = self.ds.bboxes[idx]
            if bb and bb[0] <= mx <= bb[2] and bb[1] <= my <= bb[3]:
                if point_in_shape(self.ds.shapes[idx], mx, my):
                    self._cancel_pending_advance()
                    self.pos = pos
                    self.update_view()
                    return

    def schedule_redraw(self):
        if self._redraw_job is None:
            self._redraw_job = self.after_idle(self._redraw)

    def _redraw(self):
        """레이어 합성: [항공영상] 위에 [폴리곤 RGBA 오버레이] 를 알파 블렌딩해서 한 장으로 표시."""
        self._redraw_job = None
        self.canvas.delete("map")   # 파티클("fx") 은 남겨 둔다
        if self.ds is None:
            return

        w, h = self.canvas_size()
        vx0, vy1 = self.to_map(0, 0)
        vx1, vy0 = self.to_map(w, h)
        cur = self.current_index()

        # 1) 아래 레이어: 항공영상
        base = Image.new("RGBA", (w, h), COL_BG)
        if self.bg is not None and self.var_show_bg.get():
            img, origin = self.bg.render(vx0, vy0, vx1, vy1, self.scale, self.enhance_opts())
            if img is not None:
                sx, sy = self.to_screen(*origin)
                base.paste(img, (int(round(sx)), int(round(sy))))

        # 2) 위 레이어: 폴리곤 (투명도/색 조절 가능)
        overlay = Image.new("RGBA", (w, h), (0, 0, 0, 0))
        draw = ImageDraw.Draw(overlay)
        alpha = int(round(int(self.var_alpha.get()) * 255 / 100))
        lw = int(self.var_lw.get())

        # 이미지 경계
        x0, y0 = self.to_screen(self.ds.extent[0], self.ds.extent[3])
        x1, y1 = self.to_screen(self.ds.extent[2], self.ds.extent[1])
        draw.rectangle((x0, y0, x1, y1), outline=ImageColor.getrgb(COL_EXTENT) + (200,), width=1)

        show_polys = self.var_show_polys.get()
        show_ctx = self.var_show_ctx.get()
        show_edge = self.var_show_edge.get()
        rgb = {k: ImageColor.getrgb(v) for k, v in self.colors.items()}
        rgb_edge = ImageColor.getrgb(COL_EDGE)

        if show_polys:
            for idx, bb in enumerate(self.ds.bboxes):
                if bb is None or idx == cur:
                    continue
                if bb[2] < vx0 or bb[0] > vx1 or bb[3] < vy0 or bb[1] > vy1:
                    continue
                is_edge = self.ds.edge_flags[idx]
                if is_edge and not show_edge:
                    continue  # 가장자리 폴리곤은 기본적으로 화면에 그리지 않음
                if not is_edge and not show_ctx:
                    continue
                if is_edge:
                    color, a = rgb_edge, alpha // 2
                else:
                    v = self.ds.label(idx)
                    color = rgb[LABEL_COLOR_KEYS.get(v, "unlabeled")]
                    a = alpha
                self._draw_shape(draw, self.ds.shapes[idx], color, a, lw)

        if cur is not None:
            if show_polys and self.var_show_cur.get():
                self._draw_shape(draw, self.ds.shapes[cur], rgb["current"], alpha, lw + 2)
            else:
                # 폴리곤을 끈 상태: 영상을 가리지 않도록 bbox 네 모서리에 작은 표식만
                self._draw_corner_ticks(draw, self.ds.bboxes[cur], rgb["current"])

        composed = Image.alpha_composite(base, overlay)
        self._photo = ImageTk.PhotoImage(composed)
        self.canvas.create_image(0, 0, image=self._photo, anchor="nw", tags="map")
        self.canvas.tag_lower("map")   # 파티클이 영상 위에 보이도록

    def _draw_corner_ticks(self, draw, bb, color, gap=6, size=14, lw=2):
        if bb is None:
            return
        x0, y0 = self.to_screen(bb[0], bb[3])  # 좌상
        x1, y1 = self.to_screen(bb[2], bb[1])  # 우하
        x0, y0, x1, y1 = x0 - gap, y0 - gap, x1 + gap, y1 + gap
        c = color + (255,)
        for cx, cy, dx, dy in ((x0, y0, 1, 1), (x1, y0, -1, 1), (x0, y1, 1, -1), (x1, y1, -1, -1)):
            draw.line([(cx, cy), (cx + dx * size, cy)], fill=c, width=lw)
            draw.line([(cx, cy), (cx, cy + dy * size)], fill=c, width=lw)

    def _draw_shape(self, draw, shape, color, alpha, lw):
        rings = []
        for ring in iter_rings(shape):
            rings.append([self.to_screen(p[0], p[1]) for p in ring])
        if not rings:
            return
        # 채움: 첫 링은 색으로, 이후 링(구멍)은 투명으로 덮는다
        if alpha > 0:
            for i, pts in enumerate(rings):
                if len(pts) < 3:
                    continue
                fill = color + (alpha,) if i == 0 else (0, 0, 0, 0)
                draw.polygon(pts, fill=fill)
        if lw > 0:
            for pts in rings:
                if len(pts) < 2:
                    continue
                draw.line(pts + [pts[0]], fill=color + (255,), width=lw, joint="curve")

    # -- 정보 갱신 ---------------------------------------------------------- #
    def update_view(self):
        self.schedule_redraw()
        problem = self._problem_review_on()
        self.btn_review.config(text="검토 종료" if self.review and not problem else "검토 시작…")
        self.btn_relabel.config(text="다시 라벨링 종료" if self.relabel else "다시 라벨링하기")
        self.btn_problem.config(text="문제 검토 종료" if problem else "문제 검토…")
        want_keep = self.relabel or problem   # S 버튼: 다시 라벨링 / 문제 검토 중에만
        if want_keep != bool(self.btn_keep.winfo_manager()):
            if want_keep:
                self.btn_keep.pack(fill="x", pady=2, after=self.btn_e)
            else:
                self.btn_keep.pack_forget()
        if self.ds is None:
            return
        idx = self.current_index()
        if idx != self._last_idx:
            # 다른 폴리곤으로 넘어가면 '현재 폴리곤 끄기'(X) 는 자동으로 해제
            self._last_idx = idx
            if not self.var_show_cur.get():
                self.var_show_cur.set(True)
        total = len(self.ds.order)
        normal, abnormal, ambiguous, unlabeled = self.ds.counts()
        done = total - unlabeled

        self.progress["maximum"] = max(total, 1)
        self.progress["value"] = done
        counts = f"정상 {normal} · 비정상 {abnormal} · 애매 {ambiguous}"
        if self.relabel:
            progress = f"[다시] {done}/{total} · {counts} · 바뀜 {self.ds.changed_count()}"
        else:
            progress = f"{done}/{total} 완료 · {counts}"
        self.lbl_progress.config(text=progress)

        if idx is None:
            self.lbl_title.config(text="대상 폴리곤 없음")
            self.lbl_info.config(text="")
            self.lbl_value.config(text="현재 값: —")
            self.lbl_orig.config(text="")
            return

        info_prefix = ""
        if self.review and self.review.get("ordered"):
            rv = self.review
            q = rv["queue"]
            j = rv["index"].get(self.pos)
            if j is not None:
                rv["visited"].add(self.pos)
                rv["i"] = j
                # 분류 이름은 길 수 있어서 제목에는 번호만, 분류는 아래 정보 칸 첫 줄에 (자동 줄바꿈)
                self.lbl_title.config(text=f"문제 {j + 1} / {len(q)}   (id {rv['ids'][j]})")
                info_prefix = f"분류: {rv['cats'][j]}\n"
            else:
                # 지도 클릭 / id 검색으로 목록 밖 폴리곤을 보는 중: D 로 갈 다음 번호를 알려준다
                nxt = f"다음 {rv['i'] + 2}" if rv["i"] + 1 < len(q) else "끝"
                self.lbl_title.config(text=f"문제 · 목록 밖 · {nxt} / {len(q)}   (FID {idx})")
        elif self.review:
            rv = self.review
            q = rv["queue"]
            kind = "애매한 것만" if rv["kind"] == "ambiguous" else "모두"
            j = bisect.bisect_left(q, self.pos)
            if j < len(q) and q[j] == self.pos:
                rv["visited"].add(self.pos)
                self.lbl_title.config(text=f"검토[{kind}] {j + 1} / {len(q)}   (FID {idx})")
            else:
                # 지도 클릭으로 목록 밖 폴리곤을 보는 중: 다음 항목 번호를 알려준다
                nxt = f"다음 {j + 1}" if j < len(q) else "끝"
                self.lbl_title.config(text=f"검토[{kind}] 목록 밖 · {nxt} / {len(q)}   (FID {idx})")
        else:
            prefix = "[다시] " if self.relabel else ""
            self.lbl_title.config(text=f"{prefix}{self.pos + 1} / {total} 번째   (FID {idx})")
        bb = self.ds.bboxes[idx]
        self.lbl_info.config(
            text=(
                info_prefix
                + f"면적: {shape_area(self.ds.shapes[idx]):,.1f} px²   꼭짓점: {len(self.ds.shapes[idx].points)}\n"
                f"x: {bb[0]:.0f} ~ {bb[2]:.0f}   y: {bb[1]:.0f} ~ {bb[3]:.0f}"
            )
        )
        def describe(value):
            text = "미분류" if value is None else LABEL_NAMES.get(value, f"{value} (알 수 없는 값)")
            color = self.colors[LABEL_COLOR_KEYS[value]] if value in LABEL_COLOR_KEYS else "#666666"
            return text, color

        v = self.ds.label(idx)
        text, color = describe(v)
        if self.relabel:
            o = self.ds.orig_label(idx)
            otext, ocolor = describe(o)
            if v is None:
                text = "아직 안 봄"
            changed = v is not None and v != o
            self.lbl_value.config(text=f"다시 라벨: {text}", foreground=color)
            self.lbl_orig.config(text=f"원본 라벨: {otext}" + ("     ← 바뀜" if changed else ""),
                                 foreground=ocolor)
        else:
            self.lbl_value.config(text=f"현재 값: {text}", foreground=color)

    def _update_files_label(self):
        """옆 패널 맨 위에 'SHP 번호 · 영상 파일명' 표시. 번호가 서로 다르면 빨간색으로 경고."""
        if self.ds is None:
            self.lbl_files.config(text="SHP —   ·   영상 —", foreground="#1a237e")
            return
        stem = os.path.splitext(os.path.basename(self.ds.path))[0]
        color = "#1a237e"
        if self.bg is None:
            img = "없음" if self._bg_loading is None else "로딩 중…"
        else:
            img = os.path.basename(self.bg.path)
            if os.path.splitext(img)[0].lower() != stem.lower():
                img += "\n※ SHP 번호와 영상 번호가 다릅니다!"
                color = "#c62828"
        self.lbl_files.config(text=f"SHP {stem}   ·   영상 {img}", foreground=color)

    def set_status(self, text):
        self.status.config(text=text)

    def apply_tolerance(self):
        if self.ds is None:
            return
        try:
            tol = float(self.var_tol.get())
        except ValueError:
            messagebox.showerror("허용오차", "숫자를 입력하세요.")
            return
        cur = self.current_index()
        self.ds.set_tolerance(tol)
        self.completed = False
        self.review = None   # order 가 바뀌므로 검토 목록은 무효
        if cur is not None and cur in self.ds.order:
            self.pos = self.ds.order.index(cur)
        else:
            self.pos = 0
        n_edge = len(self.ds.shapes) - len(self.ds.order)
        self.set_status(f"허용오차 {tol:g} 적용 · 가장자리 제외 {n_edge}개 · 대상 {len(self.ds.order)}개")
        self.canvas.focus_set()
        self.fit_current()
        self.update_view()


def enable_dpi_awareness():
    """Windows 배율(125% 등)에서 글자가 흐려지지 않도록 DPI-aware 로 전환. Tk 가 배율을 스스로 반영한다."""
    if sys.platform != "win32":
        return
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:  # noqa: BLE001 - 구형 Windows
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except Exception:  # noqa: BLE001
            pass


def main():
    enable_dpi_awareness()
    path = sys.argv[1] if len(sys.argv) > 1 else None
    App(path).mainloop()


if __name__ == "__main__":
    main()
