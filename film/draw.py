"""Parametric diagrams for the SMITH walkthrough. Run from the project root."""

import json
from functools import lru_cache
from math import atan2, cos, hypot, pi, sin, tau

import cairo
from timing import F, scenes

BG = "0A1321"
PANEL = "111F32"
INK = "F2F6FB"
MUT = "A2B6CC"
LOW = "46617C"
GRID = "22354C"
DARK = "142940"
M = "57EDCC"
B = "93ADF9"
G = "FFCF6C"
R = "FF857B"
V = "C3AAFF"
CY = "60C8FF"
W, H = 1920, 1080


def clip(v):
    return max(0, min(1, v))


def smooth(v):
    v = clip(v)
    return v * v * (3 - 2 * v)


def between(a, b, p):
    return tuple(x + (y - x) * p for x, y in zip(a, b))


def polar(x, y, r, t):
    return (x + r * cos(t), y + r * sin(t))


def around(x, y, r, n, t=-pi / 2):
    return [polar(x, y, r, t + tau * j / n) for j in range(n)]


def distance(a, b):
    return hypot(b[0] - a[0], b[1] - a[1])


@lru_cache(None)
def rgb(s):
    return tuple(int(s[j : j + 2], 16) / 255 for j in [0, 2, 4])


def pen(s, a=1):
    c.set_source_rgba(*rgb(s), clip(a))


def circ(pos, r, cl, alpha=1, stroke=0):
    c.new_path()
    c.arc(*pos, r, 0, tau)
    pen(cl, alpha)
    if not stroke:
        c.fill()
    else:
        c.set_line_width(stroke)
        c.stroke()


def box(x, y, w, h, cl=PANEL, r=14, alpha=1, stroke=0):
    c.new_path()
    r = min(w / 2, h / 2, r)
    for j, (u, v) in enumerate(
        [(x + w - r, y + r), (x + w - r, y + h - r), (x + r, y + h - r), (x + r, y + r)]
    ):
        c.arc(u, v, r, (j - 1) * pi / 2, j * pi / 2)
    c.close_path()
    pen(cl, alpha)
    if not stroke:
        c.fill()
    else:
        c.set_line_width(stroke)
        c.stroke()


def text(x, y, s, size=30, cl=INK, weight=1, align="c", mono=False, maxw=1450, alpha=1):
    s = str(s)
    if mono or any(z in s for z in "∧∨¬↔≠⊕∅→←⇒⇄✓×≈…′₀₁⇢≤₂₃₄₅₆₇₈₉⇆"):
        font = "DejaVu Sans Mono" if mono else "DejaVu Sans"
    else:
        font = "Lato"
    c.select_font_face(
        font,
        cairo.FONT_SLANT_NORMAL,
        cairo.FONT_WEIGHT_BOLD if weight else cairo.FONT_WEIGHT_NORMAL,
    )
    c.set_font_size(size)
    e = c.text_extents(s)
    if e.width > maxw:
        c.set_font_size(size * maxw / e.width)
        e = c.text_extents(s)
    pen(cl, alpha)
    c.move_to(
        x - e.x_bearing - {"l": 0, "c": 0.5, "r": 1}[align] * e.width,
        y - e.y_bearing - e.height / 2,
    )
    c.show_text(s)


def label(x, y, s, color=M, size=19):
    text(x, y, s.upper(), size, color, 1, mono=True)


def path(pts, cl=M, w=5, alpha=1, dash=False):
    c.new_path()
    c.move_to(*pts[0])
    for z in pts[1:]:
        c.line_to(*z)
    pen(cl, alpha)
    c.set_line_width(w)
    if dash:
        c.set_dash([9, 9])
    c.stroke()
    if dash:
        c.set_dash([])


def link(a, b, *args, **kw):
    path([a, b], *args, **kw)


def arrow(a, b, cl=M, w=4, margin=0, alpha=1):
    ang = atan2(b[1] - a[1], b[0] - a[0])
    p = polar(*a, margin, ang)
    q = polar(*b, -margin, ang)
    link(p, q, cl, w, alpha)
    path([polar(*q, -15, ang - 0.55), q, polar(*q, -15, ang + 0.55)], cl, w, alpha)


def dot(p, col=M, s=7):
    circ(p, s * 2.6, col, 0.15)
    circ(p, s + 1, col)
    circ(p, s * 0.54, INK)


def run(pts, p, col=M, w=6, base=True, trail=True, r=7):
    if base:
        path(pts, col, w, 0.22)
    ds = [distance(a, b) for a, b in zip(pts, pts[1:])]
    left = sum(ds) * clip(p)
    built = [pts[0]]
    for j, d in enumerate(ds):
        q = between(pts[j], pts[j + 1], min(1, left / max(0.01, d)))
        built.append(q)
        if left <= d:
            break
        left -= d
    if trail:
        path(built, col, w)
    dot(built[-1], col, r)


def curve(a, b, h, n=22):
    return [
        (u, v - h * 4 * (k / n) * (1 - k / n))
        for k, (u, v) in enumerate(between(a, b, k / n) for k in range(n + 1))
    ]


def node(p, s, cl=M, r=29, fill=False, fs=None):
    circ(p, r + 3, BG)
    circ(p, r, cl, 1 if fill else 0.14)
    circ(p, r, cl, 1, 3)
    if s != "":
        text(*p, s, fs or r * 0.95, BG if fill else cl, mono=True, maxw=r * 1.6)


def tag(x, y, s, cl=M, w=170, h=54, fs=24, solid=False):
    box(x - w / 2, y - h / 2, w, h, cl, 9, 1 if solid else 0.105)
    box(x - w / 2, y - h / 2, w, h, cl, 9, 0.5, 1.6)
    text(x, y, s, fs, BG if solid else cl, maxw=w - 14)


def facts(x, y, lines, space=77, w=560):
    for i, (s, col) in enumerate(lines):
        text(x, y + i * space, s, 34, col, maxw=w)


def terms(x, y, name, desc, col=M):
    label(x, y, name, col)
    text(x, y + 48, desc, 32, INK)


def table(
    x,
    y,
    width,
    headers,
    rows,
    dy=67,
    sz=27,
    active_row=-1,
    active_col=-1,
    accent=M,
    mono=True,
):
    widths = width if isinstance(width, list) else [width / len(headers)] * len(headers)
    for i, row in enumerate([headers] + rows):
        if i:
            box(
                x,
                y + dy * i - dy * 0.445,
                sum(widths),
                dy * 0.89,
                accent if i - 1 == active_row else PANEL,
                8,
                0.135 if i - 1 == active_row else 0.95,
            )
        u = x
        for h, v in enumerate(row):
            if type(v) is tuple:
                s, col = v
            else:
                s, col = (
                    v,
                    (
                        accent
                        if i > 0 and (i - 1 == active_row or h == active_col)
                        else INK
                        if i
                        else MUT
                    ),
                )
            text(
                u + widths[h] / 2,
                y + i * dy,
                s,
                sz if i else min(sz, 22),
                col,
                mono=i > 0 and mono,
                maxw=widths[h] * 0.91,
            )
            u += widths[h]


def dotlist(x, y, lines, d):
    for j, (s, col) in enumerate(lines):
        circ((x, y + j * d), 7, col)
        text(x + 24, y + j * d, s, 28, col, align="l", maxw=555)


def setup():
    global c
    back = cairo.ImageSurface(cairo.FORMAT_RGB24, W, H)
    c = cairo.Context(back)
    c.scale(W / 1600, H / 900)
    grad = cairo.RadialGradient(530, 370, 30, 600, 390, 1090)
    grad.add_color_stop_rgb(0, *rgb("11243A"))
    grad.add_color_stop_rgb(1, *rgb("070F1D"))
    c.set_source(grad)
    c.paint()
    for x in range(35, 1580, 32):
        for y in range(185, 730, 32):
            circ((x, y), 0.9, LOW, 0.40)
    for y in [162, 743]:
        link((64, y), (1536, y), GRID, 2)
    return back


back = setup()
themes = [
    "THE SEARCH PROBLEM",
    "THE REDUCTION",
    "THE EIGHT-EDGE PATH",
    "TWO TAPES",
    "THE MATCHING PROGRAM",
    "THE RING CONSTRUCTION",
    "DECODING AND SCOPE",
]


def common(i, j, p):
    group = sum(i > z for z in [2, 4, 6, 11, 14, 21])
    text(66, 49, "SMITH", 23, M, align="l", mono=True)
    text(169, 49, "/", 23, LOW)
    text(200, 49, themes[group], 20, MUT, align="l", mono=True)
    text(1534, 49, f"{i:02}   /   25", 21, MUT, align="r", mono=True)
    text(63, 110, scenes[i - 1][0], 52, INK, align="l", maxw=1210)
    for k in range(4):
        x = 1336 + 53 * k
        box(x, 106, 42, 7, GRID, 3)
        if j >= k:
            box(x, 106, 42 if j > k else 3 + 39 * p, 7, M, 3)
    text(69, 791, scenes[i - 1][1 + j].split("|")[0], 33, INK, align="l", maxw=1410)
    box(68, 831, 1464, 3, GRID, 1)
    box(68, 831, 1464 * (i - 1 + (j + p) / 4) / 25, 3, M, 1)
    text(68, 863, "LEAF   /   ODD-DEGREE SMITH", 15, MUT, mono=True, align="l")
    text(1531, 863, "PPA   /   THE TWO-HUB THEOREM", 15, G, mono=True, align="r")


def six(x, y, w, value, progress=-1, labels=None):
    pts = [(x + w * k / 5, y) for k in range(6)]
    order = [0, 3, 4, 1, 2, 5] if value else list(range(6))
    trace = []
    for k, (u, v) in enumerate(zip(order, order[1:])):
        q = curve(
            pts[u],
            pts[v],
            (1 if k % 2 == 0 else -1)
            * w
            * (0.065 if abs(u - v) == 1 else [0.13, 0, 0.215, 0, 0.13][k]),
        )
        path(q, M if k % 2 == 0 else MUT, 5)
        trace += q
    if progress >= 0:
        run(trace, progress, G, 3, False, False)
    for k, pt in enumerate(pts):
        node(
            pt,
            labels[k] if labels else k + 1,
            INK if k not in [0, 5] else G,
            min(w * 0.04, 25),
        )


def checkmark(x, y, value, r=24):
    node((x, y), "✓" if value else "×", M if value else R, r, True, fs=r * 1.25)


def matching(x, y, w, n, inside, outside, pr=-1, rad=24, scale=1, col=M):
    pts = [(x + w * k / (n - 1), y) for k in range(n)]
    arcs = {}
    for z, edges, pig in [(0, outside, MUT), (1, inside, col)]:
        for u, v in sorted(edges):
            length = abs(v - u)
            dy = scale * min(166, 41 + length * 17)
            if n == 8 and length == 3 and u % 2 == 0:
                dy += 12
            a = curve(pts[u], pts[v], dy * (1 if z else -1), 40)
            arcs[z, u] = a
            arcs[z, v] = a[::-1]
            path(a, pig, 4.5)
    if pr >= 0:
        order = [0]
        rt = []
        for k in range(n):
            a = arcs[1 - k % 2, order[-1]]
            rt += a
            order.append(pts.index(a[-1]))
            if order[-1] == 0:
                break
        run(rt, pr, G, 3, False, False, 10)
    for k, pt in enumerate(pts):
        node(pt, k, G if k == 0 else INK, rad)


def triple(x, y, idx, p, light=True):
    pts = [(x - 103, y - 99), (x + 103, y - 99), (x - 103, y + 99), (x + 103, y + 99)]
    col = [R, M, CY][idx] if light else LOW
    for u, v in [(0, 1), (2, 3)]:
        path(curve(pts[u], pts[v], 55 if u == 0 else -55), MUT if light else GRID, 4.5)
    for u, v in [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]][idx]:
        link(pts[u], pts[v], col, 6)
        if light:
            dot(between(pts[u], pts[v], p), col)
    for a, b in zip(pts, "PXAB"):
        node(a, b, G if b == "P" and light else INK if light else LOW, 28)
    label(x, 234, ["before", "after", "third"][idx], col, 22)
    if light:
        tag(
            x,
            659,
            "2 loops   /   0" if not idx else "1 circuit   /   1",
            col,
            248,
            53,
            25,
        )


def blockline(y, order, loop=False, highlight=False):
    for k, (nm, color) in enumerate(order):
        x = 330 + 452 * k
        box(x - 121, y - 57, 242, 114, color, 14, 0.095)
        box(x - 121, y - 57, 242, 114, color, 14, 0.58, 2)
        if k == 0:
            link((92, y), (x - 121, y), G, 5)
        else:
            link((x - 331, y), (x - 121, y), G, 5)
        if k == 2:
            link((x + 121, y), (1490, y), G, 5)
        if loop and k == 1:
            circ((x, y - 12), 21, R, 1, 5)
            path(
                [
                    (x - 121, y),
                    (x - 66, y),
                    (x - 47, y + 29),
                    (x + 47, y + 29),
                    (x + 66, y),
                    (x + 121, y),
                ],
                color,
                4,
            )
        else:
            arrow((x - 121, y), (x + 121, y), color, 4)
        text(x, y - 84, nm, 26, color)
    node((90, y), "P", G, 22)
    node((1490, y), "T", MUT, 22)
    if highlight:
        for a, b, x, z in [
            ("x", "", 173, 0),
            ("a", "b", 489, 604),
            ("e", "f", 939, 1075),
        ]:
            node((x, y), a, G, 20)
            if b:
                node((z, y), b, G, 20)


def ring(
    x, y, r, n=10, marked=(), keep=(), legs=False, skip=(), show=True, rad=23, ext=42
):
    pts = around(x, y, r, n)
    ends = around(x, y, r + ext, n)
    for k, a in enumerate(pts):
        if legs:
            if k in skip:
                link(a, ends[k], R, 3, 0.9, True)
            else:
                link(a, ends[k], MUT, 4)
                circ(ends[k], 5, MUT)
        link(a, pts[(k + 1) % n], LOW, 4)
    for u, v in keep:
        link(pts[u], pts[v], M, 8)
    for k, a in enumerate(pts):
        if show:
            node(a, k, G if k in marked else INK, rad, k in marked)
        else:
            circ(a, rad, G if k in marked else M if k % 2 else B)
    return pts


data = json.loads((F.parent / "checks" / "example.json").read_text())
graph = data["graph"]


def lane(x, y, s, col=M, w=500):
    text(x, y, s, 37, col, maxw=w)


def note(x, y, s, col=M, w=500):
    text(x, y, s, 25, col, 0, maxw=w)


def kfour(x, y, seq, p, color, closed=True):
    pts = [
        (x - 132, y - 137),
        (x + 132, y - 137),
        (x + 132, y + 137),
        (x - 132, y + 137),
    ]
    for a in range(4):
        for b in range(a):
            link(pts[a], pts[b], LOW, 3)
    q = [pts[k - 1] for k in seq]
    if closed:
        q += [q[0]]
    run(q, p, color, 8)
    for k, a in enumerate(pts):
        node(a, k + 1, INK, 29)


def intro(i, j, p):
    if i in (1, 2):
        t = [1, 2, 3, 4]
        t2 = (
            ([3, 2, 1, 4] if j == 1 else t if j == 0 else [1, 2, 4, 3])
            if i == 1
            else [1, 2, 4, 3]
        )
        label(402, 228, "supplied tour" if i == 1 else "fix the edge 1 to 2", G, 22)
        label(
            1190,
            228,
            (
                [
                    "the same tour",
                    "reverse and rotate",
                    "exchange two edges",
                    "a new solution",
                ]
                if i == 1
                else [
                    "closing edge removed",
                    "reverse the suffix",
                    "one pivot here",
                    "second closing path",
                ]
            )[j],
            M,
            22,
        )
        kfour(
            402, 450, t, min(1, p * 1.8) if (i, j) == (1, 0) else 1, G, i == 1 or j == 0
        )
        kfour(1190, 450, t if i == 2 and j == 0 else t2, p, M, i == 1 or j == 3)
        arrow((672, 450), (920, 450), MUT)
        if i == 1:
            lane(402, 665, "1  2  3  4  1", G)
            lane(1190, 665, "  ".join(map(str, t2 + [t2[0]])), M)
        else:
            lane(
                402,
                665,
                ["K₄   ·   all degrees 3", "1  2  3  4", "3 − 1 − 1 = 1", "leaf  1"][j],
                G,
            )
            lane(
                1190,
                665,
                ["1  2  3  4", "1  2  4  3", "odd  ↔  closing", "leaf  2"][j],
                M,
            )
    if i == 3:
        label(410, 224, "two proposals per name", MUT)
        label(1175, 224, "confirmed neighbors", M)
        names = ["000", "010", "101", "011", "110"]
        pts = [(940 + 125 * k, 410 + 55 * (k % 2)) for k in range(5)]
        entries = [
            ("000", "010", "000"),
            ("010", "000", "101"),
            ("101", "010", "011"),
            ("011", "110", "101"),
            ("110", "011", "011"),
        ]
        if j == 3:
            entries[0] = ("000", "000", "000")
        table(
            112,
            290,
            594,
            ["NAME", "FIRST", "SECOND"],
            entries,
            66,
            26,
            int(p * 5) if j < 2 else 0,
        )
        if j < 3:
            run(pts, p, M, 5)
        else:
            run(pts[1:], p, M, 5)
        for k, pt in enumerate(pts):
            node(
                pt,
                names[k],
                G if k == 0 else M if k in ((4, 1) if j == 3 else (4,)) else B,
                43,
            )
        lane(
            1180,
            605,
            ["3 bits   ·   8 names", "degree ≤ 2", "000  →  110", "000 has degree 0"][
                j
            ],
            G,
        )
        note(1180, 659, "Other names are isolated", MUT)
    if i == 4:
        for k, (x, title, desc) in enumerate(
            [
                (300, "LEAF", "two circuits"),
                (800, "SMITH", "graph + tour"),
                (1300, "LEAF", "a new answer"),
            ]
        ):
            label(x, 243, title, M if k != 1 else G, 24)
            note(x, 649, desc, INK)
        z = [(183, 461), (265, 372), (353, 465), (426, 388)]
        run(z, p, M)
        for k, v in enumerate(z):
            node(v, k, M if k in (0, 3) else B, 23)
        left = [
            (715, 366),
            (643, 346),
            (589, 391),
            (579, 457),
            (602, 515),
            (653, 537),
            (715, 515),
        ]
        right = [(1600 - x, y) for x, y in left]
        tour = left + right[::-1] + left[:1]
        run(tour, p, G)
        for v in tour[:-1]:
            circ(v, 7, G)
        if j >= 2:
            for half in [left, right]:
                node(half[0], "h", G, 22)
                node(half[-1], "s", G, 22)
        for x in [460, 1016]:
            arrow((x, 450), (x + 115, 450), MUT, 4)
        node((1300, 450), "3", M, 59, True)
        note(800, 592, "schematic", MUT)
        if j == 3:
            note(800, 700, "Only the two hubs may have degree above 3", G, 800)


def subpath(y, p, focus=(), reveal=True):
    pts = [(140 + 165 * k, y + (-62 if k % 2 == 0 else 62)) for k in range(9)]
    run(pts, p, M, 5)
    for k, (v, d) in enumerate(zip(pts, data["nodes"])):
        color = G if d["left"] else B
        node(v, str(k), color, 31, k in focus)
        if reveal:
            note(
                v[0],
                v[1] + (-63 if k % 2 == 0 else 63),
                f"color {d['color']}",
                color,
                134,
            )
    return pts


def records(i, j, p):
    if i == 5 and j == 0:
        table(
            120,
            306,
            616,
            ["NAME", "FIRST", "SECOND"],
            [["0", "1", "0"], ["1", "1", "0"]],
            90,
            36,
            int(p * 2),
        )
        a, b = (980, 411), (1370, 411)
        run([a, b], p, M)
        node(a, "0", G, 56)
        node(b, "1", G, 56)
        lane(1175, 568, "one confirmed edge", M)
        note(420, 581, "Self proposals disappear", MUT)
        return
    pts = subpath(
        367, p, ([4, 5] if i == 7 else [0, 8] if i == 6 and j else []), i > 5 or j > 1
    )
    if i == 5:
        label(344, 566, "left  ·  even positions", G, 20)
        label(1250, 566, "right  ·  odd positions", B, 20)
        lane(344, 632, "0   1   0   1   0" if j >= 2 else "5 left vertices", G)
        lane(1250, 632, "0   1   2   0" if j == 3 else "4 right vertices", B)
        if j == 3:
            note(800, 698, "Both endpoint ranks are zero", MUT)
    if i == 6:
        for k in range(0, 9, 2):
            x = pts[k][0]
            opts = ["0, 1", "0, 1", "1, 2", "2, 0", "0, 1"][k // 2]
            formal = k in (0, 8)
            if formal and j in (0, 1, 3):
                opts = "0"
            tag(x, 606, "{ " + opts + " }", R if formal and j == 2 else G, 165, 64, 30)
            note(x, 686, "leaf" if formal else "two choices", MUT, 240)
    if i == 7:
        for k, x, col in [(4, 450, G), (5, 1150, B)]:
            if k == 5 and j == 0:
                continue
            n = data["nodes"][k]
            label(x, 548, "left record  ·  4" if k == 4 else "right record  ·  5", col)
            val = "choose 01" if k == 4 else "choose 0"
            if j > 1:
                raw = n["record"]
                val = "   ".join(
                    [raw[: -5 * (2 if k == 4 else 3)]]
                    + [raw[z : z + 5] for z in range(1 if k == 4 else 3, len(raw), 5)]
                )
            text(x, 616, val, 32, col, mono=True, maxw=650)
            if j == 3:
                for t in range(24):
                    box(
                        x - 270 + t * 23, 664, 17, 17, col, 3, 1 if t < 24 * p else 0.15
                    )
        if j >= 1:
            lane(800, 616, "↔", M)


def logic(i, j, p):
    if i == 8:
        rows = [
            ["2", "1", "0", "00   10"],
            ["4", "1", "1", "10   01"],
            ["6", "0", "1", "00   01"],
            ["leaf", "1", "0", "00   10"],
        ]
        table(
            102,
            289,
            [175, 105, 105, 228],
            ["LEFT", "A", "T", "OPTIONS"],
            rows,
            80,
            32,
            [-1, 0, 1, 3][j],
        )
        opts = ["00", "10", "01", "11"]
        on = [(0, 1, 2), (0, 1), (1, 2), (0,)][j]
        for k, v in enumerate(opts):
            x = 965 + 325 * (k % 2)
            y = 367 + 145 * (k // 2)
            tag(
                x,
                y,
                v,
                M if k in on else R if j == 3 and k == 1 else LOW,
                214,
                91,
                44,
                k in on,
            )
            if k in on and k == on[int(p * len(on)) % len(on)]:
                circ((x - 80, y), 7, BG)
        note(
            1125,
            260,
            [
                "color codes",
                "start with y = 0 when A = 1",
                "after selection at 4",
                "after the veto at a leaf",
            ][j],
            INK,
            680,
        )
        note(
            1125,
            644,
            [
                "11 is unused",
                "x can be 0 or 1",
                "00 leaves, 01 enters",
                "10 is the unique loss",
            ][j],
            G,
        )
    if i == 9:
        label(800, 236, "one incidence   /   two tapes", MUT)
        for k, (y, col, s) in enumerate([(373, G, "LEFT"), (498, B, "RIGHT")]):
            text(175, y, s, 27, col, align="l")
            tt = data["nodes"][4 + k]["record"]
            for z, bit in enumerate(tt):
                show = (
                    (k == 0 or z < 2 or z / len(tt) < p)
                    if j < 2
                    else (k == 1 or z == 0 or z / len(tt) < p)
                    if j == 2
                    else True
                )
                x = 392 + 58 * z
                box(x - 23, y - 31, 46, 62, col, 7, 0.22 if show else 0.045)
                text(x, y, bit if show else "0", 29, col if show else LOW, mono=True)
        note(
            800,
            626,
            [
                "left → right",
                "check prefix   /   write   /   check zero tail",
                "right → left",
                "evaluate every test on the same bits",
            ][j],
            M,
            1200,
        )
        note(
            800,
            690,
            "Record fields shown here. Gate traces follow each record.",
            MUT,
            1170,
        )
    if i == 10:
        table(
            120,
            276,
            [172, 108, 150, 150, 162],
            ["PRODUCT", "w", "OLD", "NEW", "CHANGE"],
            [[0, 0, 1, 1, 0], [0, 1, 0, 0, 0], [1, 0, 1, 0, 1], [1, 1, 0, 1, 1]],
            77,
            32,
            2 * (j % 2) + min(1, int(2 * p)) if j < 2 else -1,
        )
        label(
            1183,
            268,
            ["write 0", "write 1", "target w", "only one public step"][j],
            G,
            24,
        )
        lane(
            1183,
            408,
            ["w = 0", "w = 1", "change = guard ∧ ab", "324 events"][j],
            M,
            603,
        )
        lane(
            1183,
            506,
            [
                "unchanged",
                "both rows flip",
                "w disappears",
                "323 private   +   1 public",
            ][j],
            INK,
            600,
        )
        note(796, 682, "Truth values when the guard holds", MUT, 920)
    if i == 11:
        label(800, 232, "a leaf assignment   /   layer 3", MUT)
        for k, code in enumerate(["0000", "1000", "1100", "1110", "1111"]):
            x = 236 + k * 284
            if k < 2:
                run([(x, 426), (x + 284, 426)], p, [M, B][k], 7)
            tag(x, 426, code, G if k == 2 else INK if k < 2 else LOW, 144, 71, 28, True)
            note(x, 343, "layer " + str(k + 1), MUT)
        if j >= 2:
            link((804, 465), (804, 571), G, 6)
            node((804, 585), "M", G, 29, True)
        note(
            800,
            679,
            [
                "Tag = 1   ·   first four clock bits shown",
                "The clock edge into layer 3 is present",
                "The next clock edge is absent. The mark is present.",
                "Two clock colors   +   one color for data and marks",
            ][j],
            INK,
            1300,
        )
    if i == 12:
        for k in range(3):
            triple(300 + 500 * k, 446, k, p, k < j or j >= 2)
        if j == 0:
            tag(800, 660, "gray paths fixed outside", G, 480, 54, 26)


def frame(i, j, p):
    global c
    surface = cairo.ImageSurface(cairo.FORMAT_RGB24, W, H)
    c = cairo.Context(surface)
    c.set_source_surface(back, 0, 0)
    c.paint()
    c.scale(W / 1600, H / 900)
    c.set_line_cap(cairo.LINE_CAP_ROUND)
    c.set_line_join(cairo.LINE_JOIN_ROUND)
    common(i, j, p)
    c.save()
    (
        intro
        if i <= 4
        else records
        if i <= 7
        else logic
        if i <= 12
        else physical
        if i <= 19
        else close
    )(i, j, smooth(p))
    c.restore()
    return surface


def physical(i, j, p):
    if i == 13:
        if j < 2:
            six(254, 440, 1092, j, p)
            label(800, 233, "zero signal" if not j else "one signal", M, 23)
            note(
                800, 653, ["1   2   3   4   5   6", "1   4   5   2   3   6"][j], G, 880
            )
        if j == 2:
            for k in range(2):
                triple(510 + 550 * k, 445, k, p)
            arrow((700, 445), (867, 445), G)
        if j == 3:
            for k in range(3):
                x = 100 + 477 * k
                six(x, 427, 376, k % 2, p, range([1, 7, 15][k], [7, 13, 21][k]))
                label(x + 188, 300, "read " + str(k + 1))
            lane(800, 617, "pads   (13,14)    (21,22)    (23,24)", G, 1200)
            note(800, 678, "program 0 to 23    /    data 1 to 24", MUT, 790)
    if i == 14:
        names = [
            ["first block", "second block", "last block"],
            ["old boundary", "guard", "before"],
            ["boundary", "guard", "main block"],
            ["guard", "center", "new boundary"],
        ][j]
        blockline(397, list(zip(names, [B, M, G])))
        if j == 0:
            blockline(650, [("path", M), ("detached loop", R), ("path", M)], True)
        else:
            z = [
                "",
                "old test stays in force",
                "passing state at every prefix",
                "undo the temporary blocks",
            ][j]
            run([(203, 565), (1400, 565)], p, G, 3)
            lane(800, 650, z, M, 1180)
    if i in (15, 17, 18):
        n = 10
        k = [1, 3, 5, 7][j]
        gap = i == 17 and j > 0 or i == 15 and j == 3 or i == 18 and j == 3
        phase = int(p > 0.5)
        edges = [
            (t, (t + 1) % n)
            for t in range(n)
            if ((t if t < k else t - k) % 2 == 0 if gap else t % 2 == 1 - phase)
        ]
        pts = ring(
            423,
            450,
            211,
            10,
            (0, k) if gap else (),
            edges if i != 15 or j == 3 else (),
            True,
            (0, k) if gap else (0,),
        )
        if gap:
            link(pts[0], pts[k], G, 3, 1, True)
        if i == 15:
            if j in (1, 2):
                cut = 2 + 2 * min(3, int(p * 4))
                link(pts[0], pts[cut], M, 5)
                link(pts[1], pts[9], B, 4)
                for k0 in [*range(2, cut, 2), *range(cut + 1, 9, 2)]:
                    link(pts[k0], pts[k0 + 1], M, 6)
            label(1125, 267, "a four-command example", MUT)
            lane(
                1125,
                393,
                ["N = 2L + 2", "split at a socket", "move the boundary", "two gaps"][j],
                G,
                690,
            )
            lane(
                1125,
                489,
                [
                    "4 → 10 positions",
                    "pass or perform",
                    "one command at a time",
                    "j = 2k + 1",
                ][j],
                M,
                660,
            )
            note(1125, 632, "Root schematic   /   wires suppressed", MUT, 700)
        if i == 17:
            label(1120, 241, "ordinary ring", MUT)
            lane(
                1120,
                365,
                ("phase " + str(phase)) if j == 0 else "gaps at 0 and " + str(k),
                G,
            )
            lane(
                1120,
                465,
                [
                    "read edge (0,1)",
                    "two edges at the hole",
                    "even intervals",
                    "a public change",
                ][j],
                M,
                695,
            )
            note(1120, 608, "Green edges kept   /   gray edges omitted", MUT, 694)
        if i == 18:
            node((850, 433), "j", G, 27)
            if j != 3:
                link(pts[0], (850, 433), G, 5)
            else:
                link(pts[0], (850, 433), R, 3, 1, True)
            if j == 0:
                lane(1170, 429, "private marker", G)
            if j in (1, 2):
                label(1224, 263, "stored bit = " + str(phase), B)
                six(1018, 419, 420, phase, p)
                if j == 2:
                    six(1018, 603, 420, phase, p)
            if j == 3:
                lane(1195, 430, "entry omitted", R)
            note(420, 708, "child ring   /   schematic", MUT)
    if i == 16:
        a, b, pa, pb, s, h = (
            (214, 506),
            (1386, 506),
            (603, 506),
            (997, 506),
            (602, 269),
            (998, 269),
        )
        link(s, h, G, 8)
        for v in (pa, pb):
            if j > 0:
                link(h, v, MUT, 4)
        if j < 1:
            link(a, b, MUT, 3, 1, True)
        else:
            path([a, pa, pb, b], MUT, 5)
            if j >= 2:
                run([s, h, pa, pb, b], p, M, 9)
            if j == 3:
                link(a, pa, BG, 9)
                link(a, pa, R, 4, 1, True)
                tag(410, 579, "lost attachment", R, 273)
        for v, t in [(a, "a"), (b, "b"), (s, "s"), (h, "h")] + (
            [(pa, "pa"), (pb, "pb")] if j else []
        ):
            node(v, t, G if v in (s, h) else R if j == 3 and v == a else INK, 39)
        label(802, 211, "marked edge", G)
        lane(
            810,
            675,
            [
                "each wire has two owners",
                "two new vertices per wire",
                "h uses precisely two edges",
                "a is the hole",
            ][j],
            M,
            1170,
        )
    if i == 19:
        which = [0, 1, 2, 2][j]
        ext = [
            [(0, 7), (1, 2), (3, 4), (5, 6)],
            [(0, 2), (1, 7), (3, 4), (5, 6)],
            [(0, 7), (1, 2), (3, 5), (4, 6)],
        ][which]
        seq = data["storage"][which]
        idx = min(int(p * len(seq)), len(seq) - 1)
        label(
            800,
            223,
            ["later read", "earlier read", "main write", "main write"][j],
            M,
            24,
        )
        matching(230, 447, 1140, 8, seq[idx], ext, p, 30, 0.88)
        note(
            800,
            653,
            "Connectivity for each prefix, including the initial state",
            MUT,
            970,
        )
        for t in range(len(seq)):
            tag(
                800 + (t - (len(seq) - 1) / 2) * 78,
                704,
                "1",
                G if t == idx else M,
                54,
                40,
                23,
                t == idx,
            )


def chord(j, p):
    at = 9 if j == 2 else min(29, int(30 * p))
    d = data["cases"][at]
    k = d["hole"]
    active = j >= 2
    keep = d["keep"] if active else list(range(1 - int(p > 0.5), 58, 2))
    pts = ring(
        414,
        448,
        220,
        58,
        (19, 25),
        [(r, (r + 1) % 58) for r in keep],
        False,
        (),
        False,
        6,
    )
    if j == 0 or j == 1 or not d["omit"]:
        link(pts[19], pts[25], G, 6)
    else:
        link(pts[19], pts[25], G, 3, 1, True)
    for r in [0, 19, 25] + ([k] if active else []):
        xy = polar(414, 448, 257, -pi / 2 + r * tau / 58)
        if r == k and active and (17 <= k <= 27 or k in (1, 57)):
            xy = polar(414, 448, 300, -pi / 2 + r * tau / 58)
        link(pts[r], xy, G, 1.6)
        node(xy, r, G if r != k or not active else R, 18, True)
    label(1150, 237, "58-position base ring", G, 24)
    if not active:
        lane(1150, 350, ["T = 1,   x = 0", "chord 19 — 25"][j], M, 600)
        lane(1150, 463, ["A = 0   or   A = 1", "phase " + str(int(p > 0.5))][j], INK)
        note(1150, 594, "Permanent pairs omitted for clarity", MUT, 700)
    elif j == 2:
        table(
            870,
            360,
            [333, 220],
            ["CHORD", "HOLES"],
            [["kept", "27"], ["omitted", "3"]],
            87,
            31,
            1,
        )
        note(1140, 635, "Extra holes at 20, 22 and 24", G, 620)
    else:
        table(
            856,
            336,
            [260, 286],
            ["EXTERIOR", "COMPONENTS"],
            [["A = 0", d["loops"][0]], ["A = 1", d["loops"][1]]],
            84,
            30,
        )
        lane(1130, 623, "hole " + str(k) + "   /   disconnected", R, 671)


def close(i, j, p):
    if i == 20:
        chord(j, p)
    if i == 21:
        pts = [(132 + 58 * k, 410) for k in range(24)]
        for u, v in data["cell"]:
            if u < 24 and v < 24:
                path(curve(pts[u], pts[v], 60 + (v - u) * 8), B, 3)
        k = 2 * min(11, int(p * 12)) + 1
        for a in range(23):
            on = (a if j < 3 or a < k else a - k) % 2 == (0 if j == 3 else int(p < 0.5))
            link(pts[a], pts[a + 1], M if on else LOW, 6)
        for a, v in enumerate(pts):
            node(v, a, R if j == 3 and k == a else INK, 17, j == 3 and a == k)
        label(800, 212, "one extension   /   internal pairs shown", MUT)
        for u, v in data["cell"]:
            if 24 <= v < 30:
                q = (450 + (v - 24) * 143, 605)
                link(pts[u], q, LOW, 2)
                node(q, v, B, 22)
        note(
            800,
            696,
            [
                "new read contacts 24 to 29",
                "new signal agrees with stored bit",
                "same disconnection after tracing",
                "hole " + str(k) + "   /   two components",
            ][j],
            G,
            980,
        )
    if i == 22:
        name = int(p > 0.5) if j == 3 else 0
        raw = data["tapes"][name]
        label(800, 218, "marked tour   /   child phases", MUT)
        for k, v in enumerate(raw):
            a, b = divmod(k, 38)
            box(
                215 + b * 31,
                271 + a * 36,
                23,
                26,
                M if v == "1" else LOW,
                4,
                1 if k < 323 * p else 0.23,
            )
        note(800, 635, "public root position   " + format(data["public"], ","), G, 850)
        lane(
            800,
            700,
            [
                "no other hole can work",
                "read the name after the color",
                "one assignment per leaf",
                "C" + str(name) + "   →   leaf " + str(name),
            ][j],
            INK,
            1122,
        )
    if i == 23:
        selected = 0 if j < 3 else min(3, int(p * 4))
        pair = data["pairs"][selected]
        for side, x in enumerate([456, 1144]):
            h = (x, 262)
            s = (x, 608)
            pts = (
                [h]
                + [
                    polar(x, 435, 173, -pi / 2 + (1 if side else -1) * k * pi / 8)
                    for k in range(1, 8)
                ]
                + [s]
            )
            col = M if pair[side] == "1" else G
            if j == 2:
                link(h, s, col, 4, 1, True)
            run(pts, p, col, 7)
            for v in pts[1:-1]:
                circ(v, 9, col)
            node(h, "h", col, 31)
            node(s, "s", col, 31)
            tag(x + (-80 if not side else 80), 435, "C" + pair[side], col, 90, 52)
        for y in [262, 608]:
            if j != 2:
                link((492, y), (1108, y), B, 6)
        label(
            800,
            365,
            ["two copies", "cut size = 2", "restore the marks", "ordered pair"][j],
            B,
            23,
        )
        lane(800, 453, "( C" + pair[0] + " , C" + pair[1] + " )", INK)
        note(
            800,
            527,
            "supplied" if not selected else "decode leaf 1",
            G if not selected else M,
        )
        note(800, 688, "Each arc represents a complete spanning path.", MUT, 900)
    if i == 24:
        numbers = [
            (data["width"], "tape bits"),
            (data["events"], "events"),
            (graph["marked_vertices"], "one marked graph"),
            (graph["ordinary_vertices"], "doubled graph"),
        ]
        label(440, 257, "one-edge instance", MUT)
        lane(440, 412, format(numbers[j][0], ","), G, 640)
        note(440, 488, numbers[j][1], INK)
        for t in range(19):
            for a in range(17):
                box(
                    245 + 21 * t,
                    575 + 6 * a,
                    16,
                    4,
                    B,
                    1,
                    1 if (17 * t + a) < 323 * p else 0.13,
                )
        table(
            830,
            315,
            [391, 282],
            ["PYTHON BUILD", "COUNT"],
            [
                [k, format(graph[v], ",")]
                for k, v in [
                    ("storage rings", "storage_children"),
                    ("root commands", "root_commands"),
                    ("hub degree", "hub_degree"),
                    ("final edges", "ordinary_edges"),
                ]
            ],
            75,
            28,
            [0, 1, 0, 2][j],
        )
    if i == 25:
        labels = ["LEAF", "SMITH", "a LEAF answer"]
        for k, x in enumerate([310, 800, 1290]):
            tag(x, 335, labels[k], (G, M, B)[k], 325, 100, 34, True)
            if k < 2:
                run([(x + 164, 335), (x + 324, 335)], p, MUT, 5)
        lane(
            800,
            505,
            [
                "Every valid alternative must decode",
                "Lean theorem   /   Python instance",
                "Odd-degree SMITH is PPA-complete",
                "What if every degree is three?",
            ][j],
            M if j != 3 else G,
            1300,
        )
        note(
            800,
            603,
            [
                "Two adjacent hubs of equal odd degree",
                "All input circuits   /   two constant circuits",
                "Lean verifies hardness. The article includes membership.",
                "This construction leaves cubic SMITH open.",
            ][j],
            INK,
            1280,
        )
        note(800, 687, "SmithOdd.TwoHubs.all_instances_and_all_tours", MUT, 1120)
