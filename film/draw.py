"""Parametric diagrams for the SMITH walkthrough. Run from the project root."""

import json
from functools import lru_cache
from math import atan2, cos, hypot, pi, sin, tau

import cairo
from script import F, scenes
from chapters import chapters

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


def common(i, j, p):
    group = chapters[i - 1][0]
    text(66, 49, "SMITH", 23, M, align="l", mono=True)
    text(169, 49, "/", 23, LOW)
    text(200, 49, group, 20, MUT, align="l", mono=True)
    text(1534, 49, f"{i:02}   /   {len(scenes)}", 21, MUT, align="r", mono=True)
    text(63, 110, scenes[i - 1][0], 52, INK, align="l", maxw=1210)
    for k in range(4):
        x = 1336 + 53 * k
        box(x, 106, 42, 7, GRID, 3)
        if j >= k:
            box(x, 106, 42 if j > k else 3 + 39 * p, 7, M, 3)
    text(69, 791, scenes[i - 1][1 + j].split("|")[0], 33, INK, align="l", maxw=1410)
    box(68, 831, 1464, 3, GRID, 1)
    box(68, 831, 1464 * (i - 1 + (j + p) / 4) / len(scenes), 3, M, 1)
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
    for a, b in zip(pts, "0dab"):
        node(a, b, G if b == "0" and light else INK if light else LOW, 28)
    label(x, 234, ["before", "after", "third"][idx], col, 22)
    if light:
        tag(
            x,
            659,
            "2 loops   /   0" if not idx else "1 loop   /   1",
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


def plan(j, p):
    """Repeated view of the four stages, with the active step enlarged."""
    for k, (x, name) in enumerate(
        zip(
            [254, 622, 982, 1348],
            ["leaf", "change", "marked tour", "pair of tours"],
        )
    ):
        tag(x, 226, name, M if k == j else MUT, 287, 58, 25, k == j)
        if k < 3:
            arrow((x + 155, 226), (x + 205, 226), LOW, 3)
    if j == 0:
        pts = [(275, 481), (533, 380), (800, 481), (1067, 380), (1325, 481)]
        run(pts, p, M, 7)
        for k, pt in enumerate(pts):
            node(
                pt,
                ["000", "010", "101", "011", "110"][k],
                G if not k else M if k == 4 else B,
                45,
            )
        label(275, 586, "known leaf", G)
        label(1325, 586, "another leaf", M)
        lane(800, 673, "One neighbor at either end", INK, 960)
    elif j == 1:
        for k, x in enumerate((395, 1205)):
            label(
                x,
                335,
                ["before the public test", "after the public test"][k],
                G if not k else M,
            )
            a, b, d = (x - 150, 506), (x + 134, 436), (x + 134, 586)
            link(a, (b[0] - 103, b[1]), B, 6)
            link(a, (d[0] - 103, d[1]), R, 4, 1, True)
            node(a, "u", G, 42)
            tag(*b, "real edge", B, 205)
            tag(*d, "extra choice", R if not k else MUT, 205)
            if k:
                cross = between(a, (d[0] - 103, d[1]), 0.58)
                for dy in (-18, 18):
                    link(
                        (cross[0] - 18, cross[1] - dy),
                        (cross[0] + 18, cross[1] + dy),
                        R,
                        6,
                    )
            else:
                dot(between(a, (d[0] - 103, d[1]), clip(1.8 * p)), R, 10)
        arrow((708, 506), (892, 506), M, 5)
        note(
            800,
            669,
            "The same assignment passes before the test and fails afterwards.",
            INK,
            1270,
        )
    elif j == 2:
        for k, x in enumerate((323, 800, 1277)):
            pts = [(x - 85, 400), (x + 85, 400), (x - 85, 530), (x + 85, 530)]
            ink = [M, R, G][k]
            for u, v in ((0, 1), (2, 3)):
                path(curve(pts[u], pts[v], 54 if u == 0 else -54), MUT, 4)
            for u, v in [[(0, 2), (1, 3)], [(0, 1), (2, 3)], [(0, 3), (1, 2)]][k]:
                link(pts[u], pts[v], ink, 6)
                dot(between(pts[u], pts[v], p), ink)
            for pt in pts:
                circ(pt, 11, INK)
            label(x, 314, ["before", "after", "third pairing"][k], ink)
            tag(
                x,
                663,
                ["one loop", "two loops", "one loop"][k],
                ink,
                242,
                54,
                25,
            )
    else:
        for k, x in enumerate((381, 849)):
            points = [
                (
                    x + (-1 if not k else 1) * 135 * sin(a * pi / 10),
                    471 - 138 * cos(a * pi / 10),
                )
                for a in range(11)
            ]
            col = M if k and p > 0.44 else G
            run(points, p, col, 6)
            for pt in points:
                circ(pt, 8, col)
            node((x, 471), "110" if k and p > 0.44 else "000", col, 56)
        for y in (333, 609):
            link((381, y), (849, y), B, 6)
        arrow((1058, 474), (1170, 474), MUT)
        label(
            1332,
            390,
            "decoded leaf" if p > 0.44 else "known leaf",
            M if p > 0.44 else G,
        )
        node((1332, 505), "110" if p > 0.44 else "000", M if p > 0.44 else G, 59, True)
        note(
            615,
            683,
            "One changed half suffices"
            if p > 0.44
            else "Two copies of the supplied tour",
            INK,
            920,
        )


def colors(j, p):
    pts = [(136 + 166 * k, 425 + (-77 if k % 2 == 0 else 77)) for k in range(9)]
    colors = [0, 0, 1, 1, 0, 0, 1, 1, 0] if j < 3 else [0, 0, 1, 1, 0, 2, 1, 0, 0]
    label(533, 224, "left vertices  /  upper row", G, 21)
    label(1067, 224, "right vertices  /  lower row", B, 21)
    for k, (a, b) in enumerate(zip(pts, pts[1:])):
        if j == 2 and p > k / 8:
            arrow(a, b, M, 6, 42)
        else:
            link(a, b, LOW if j else M, 5)
    for k, v in enumerate(pts):
        col = B if k % 2 else G
        if j == 3 and k == 5:
            col = M
        if j >= 1 or k in [2, 3]:
            node(
                v,
                colors[k],
                col,
                39,
                k in ([2, 4] if j == 1 else [5] if j == 3 else []),
            )
        else:
            node(v, "", col, 39)
        if j == 2 and k not in [0, 8]:
            note(v[0], v[1] + (74 if k % 2 else -74), "one in, one out", INK, 187)
    if j == 0:
        a, b = pts[2], pts[3]
        link(between(a, b, 0.15), between(a, b, 0.85), M, 8)
        dot(between(a, b, 0.16 + 0.68 * p), M, 10)
    if j == 1:
        run([pts[2], pts[3], pts[4]], p, M, 4, False, False)
    if j == 3:
        run([pts[3], pts[4], pts[5]], p, M, 4, False, False)
    lane(
        800,
        669,
        [
            "Choose a neighbor by its color",
            "Each internal vertex sees both colors",
            "One consistent direction along the entire path",
            "Color 2 separates the endpoint choices",
        ][j],
        INK,
        1200,
    )


def intro(i, j, p):
    if i == 1:
        t = [1, 2, 3, 4]
        t2 = [3, 2, 1, 4] if j == 1 else t if not j else [1, 2, 4, 3]
        label(402, 228, "supplied tour", G, 22)
        label(
            1190,
            228,
            [
                "the same tour",
                "reverse and rotate",
                "exchange two edges",
                "a genuine solution",
            ][j],
            M,
            22,
        )
        kfour(402, 450, t, min(1, p * 1.8) if not j else 1, G)
        kfour(1190, 450, t2, p, M)
        arrow((672, 450), (920, 450), MUT)
        lane(402, 665, "1  2  3  4  1", G)
        lane(1190, 665, "  ".join(map(str, t2 + [t2[0]])), M)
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
        colors(j, p)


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
        label(800, 236, "one fixed assignment   /   two records", MUT)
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
                text(x, y, bit, 29, col if show else MUT, mono=True)
        note(
            800,
            626,
            [
                "Keep the bits still. Change which equations we check.",
                "Check the prefix, the current equation and the remaining zeros.",
                "Both descriptions specify the same short edge.",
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
    from keys import diagram

    diagram(i, j, smooth(clip((p - 0.025) / 0.89)))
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
        k = 5 if i == 15 else [1, 3, 5, 7][j]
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
            i != 15,
            (0, k) if gap else (0,) if i == 18 else (),
        )
        if gap and i != 15:
            for v in [pts[0], pts[k]]:
                circ(v, 35, G, 0.45, 3)
        if i == 15:
            # Use the exact fixed wiring of the ten-position example. The
            # redirection is between the external ends, not two ring vertices.
            example = data["ring"]
            sockets = around(423, 450, 211, 10)
            tips = around(423, 450, 259, 10)
            names = around(423, 450, 275, 10)
            for a, b in example["wires"]:
                if b < 10:
                    link(sockets[a], sockets[b], MUT, 4)
                else:
                    if not gap or a not in (0, k):
                        link(sockets[a], tips[a], MUT, 3)
                    else:
                        link(sockets[a], tips[a], R, 2, 0.72, True)
                    text(
                        *names[a],
                        "t" + str(b - 10),
                        22,
                        G if gap and a in (0, k) else MUT,
                        mono=True,
                    )
            if gap:
                route = [
                    (440 + 335 * sin(pi * step / 40), 450 - 275 * cos(pi * step / 40))
                    for step in range(41)
                ]
                path(route, G, 3, 1, True)
                run(route, p, G, 3, False, False)
            row = 2 if j == 1 else 1 + min(3, int(p * 4))
            if j in (1, 2):
                cut = 2 * row
                link(pts[1], pts[9], M, 5)
                link(pts[0], pts[cut], BG, 11)
                link(pts[0], pts[cut], M, 6)
                for k0 in [*range(2, cut, 2), *range(cut + 1, 9, 2)]:
                    link(pts[k0], pts[k0 + 1], M, 7)
                dot(between(pts[0], pts[cut], p if j == 1 else (p * 4) % 1), G, 8)
            for m, pt in enumerate(pts):
                node(pt, m, G if gap and m in (0, k) else INK, 23, gap and m in (0, k))
            label(1148, 247, "four commands  /  ten positions", MUT)
            lane(
                1148,
                351,
                [
                    "N = 2L + 2",
                    "Auxiliary row 2",
                    "Auxiliary row " + str(row),
                    "Gaps at 0 and 5",
                ][j],
                G,
                681,
            )
            if j == 0:
                for m, cmd in enumerate(example["commands"]):
                    tag(
                        915 + 156 * m,
                        480,
                        "(%d, %d)" % tuple(cmd),
                        B,
                        132,
                        57,
                        26,
                        m == min(int(p * 4), 3),
                    )
                note(1148, 595, "Fixed wires in gray", MUT, 660)
            elif j == 1:
                lane(1148, 475, "(0, 4)    (1, 9)", M, 644)
                note(1148, 572, "The remaining sockets pair consecutively.", INK, 660)
            else:
                counts = example["results"][0]["counts"]
                for m, nc in enumerate(counts):
                    note(909 + 118 * m, 447, "W" + str(m), MUT, 72)
                    tag(
                        909 + 118 * m,
                        512,
                        str(nc),
                        M if nc == 1 else B,
                        85,
                        57,
                        26,
                        m == row if j == 2 else m in [2, 3],
                    )
                note(
                    1148,
                    592,
                    "Loop counts with consecutive exterior pairs",
                    MUT,
                    654,
                )
                note(
                    1148,
                    658,
                    "Only W3 gives a single loop."
                    if j == 2
                    else "2 loops → 1 loop   ·   The gap passes.",
                    M,
                    660,
                )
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
                    "a possible comparison",
                ][j],
                M,
                695,
            )
            note(1120, 608, "Green edges kept   /   gray edges omitted", MUT, 694)
        if i == 18:
            line = curve(pts[0], (850, 433), 102)
            path(line, G if j != 3 else R, 4, 1, j == 3)
            node(pts[0], 0, G if j == 3 else INK, 23, j == 3)
            node((850, 433), "j", G, 27)
            if j == 0:
                lane(1170, 429, "private marker", G)
            if j in (1, 2):
                label(1224, 263, "stored bit = " + str(phase), B)
                six(1018, 419, 420, phase, p)
                if j == 2:
                    six(1018, 603, 420, phase, p)
            if j == 3:
                lane(1195, 430, "entry omitted", R)
            note(858, 699, "child ring   /   schematic", MUT)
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
            link((266, 269), s, B, 5)
            node((266, 269), 0, B, 32)
            label(338, 353, "entry to main ring", B, 19)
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
                "h is the hub   ·   s is the start",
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
            "Number of loops after each command, starting with the initial state",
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
    if j == 0:
        label(800, 233, "The ordinary write fails at the selector", G, 23)
        lane(800, 314, "T = 1,   x = 0", INK, 900)
        step = min(6, int(p * 7))
        for value, y in enumerate((439, 545)):
            lane(288, y, "A = " + str(value), M, 282)
            for m in range(7):
                count = 2 if not value and m == 1 else 1
                tag(
                    510 + m * 148,
                    y,
                    str(count),
                    R if count > 1 else B,
                    105,
                    65,
                    32,
                    step == m or count > 1,
                )
                if not value:
                    note(510 + m * 148, y - 59, "start" if not m else str(m), MUT, 113)
        note(
            800,
            665,
            "Loop counts after each command   ·   A second loop exposes a change",
            INK,
            1366,
        )
        return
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
    if j == 1 or not d["omit"]:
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
        lane(1150, 350, "chord 19 — 25", M, 600)
        lane(1150, 463, "phase " + str(int(p > 0.5)), INK)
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
        if j in (1, 3):
            box(243, 268, 29, 32, G, 4, 1, 3)
            path([(258, 267), (258, 231), (358, 231)], G, 3)
            text(374, 231, "name bit = " + raw[1], 22, G, align="l")
            box(
                212 + 31 * (data["left"] % 38),
                268 + 36 * (data["left"] // 38),
                29,
                32,
                B,
                4,
                1,
                3,
            )
            note(
                800,
                635,
                "Gold frame   /   name bit     ·     Blue frame   /   x",
                INK,
                1023,
            )
        else:
            note(
                800,
                635,
                "public root position   " + format(data["public"], ","),
                G,
                850,
            )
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
            ["two halves", "cut size = 2", "restore the marks", "ordered pair"][j],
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
        if j in (1, 2):
            label(395, 225, "fix the edge 1 to 2", G)
            label(
                1190,
                225,
                "rotate at vertex 2" if j == 1 else "a second closing path",
                M,
            )
            kfour(395, 450, [1, 2, 3, 4], 1, G, False)
            kfour(1190, 450, [1, 2, 4, 3], p, M, j == 2)
            arrow((644, 450), (950, 450), MUT)
            lane(395, 666, "1  2  3  4" if j == 1 else "3 − 1 − 1 = 1 move", G)
            lane(1190, 666, "1  2  4  3" if j == 1 else "odd  ↔  closing", M)
            note(800, 290, "Thomason’s rotations", MUT, 445)
            if j == 2:
                text(800, 529, "degree − previous − start", 24, G, maxw=440)
            note(800, 601, "Papadimitriou’s PPA argument", MUT, 455)
            return
        for k, x in enumerate([310, 800, 1290]):
            tag(
                x,
                335,
                ["LEAF", "SMITH", "a LEAF answer"][k],
                (G, M, B)[k],
                325,
                100,
                34,
                True,
            )
            if k < 2:
                run([(x + 164, 335), (x + 324, 335)], p, MUT, 5)
        lane(
            800,
            505,
            "Every valid alternative must decode"
            if not j
            else "Odd-degree SMITH is PPA-complete",
            M if not j else G,
            1300,
        )
        note(
            800,
            600,
            "Two adjacent hubs of equal odd degree"
            if not j
            else "Is cubic SMITH PPA-complete?",
            INK,
            1280,
        )
        note(
            800,
            689,
            "SmithOdd.TwoHubs.all_instances_and_all_tours"
            if not j
            else "Membership by rotations    ·    Hardness by the two-hub reduction",
            MUT,
            1260,
        )
