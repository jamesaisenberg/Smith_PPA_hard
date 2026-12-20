"""A one-bit LEAF instance. First an exhaustive shortcut, then the actual compiler."""

import json
from itertools import combinations
from math import pi
import cairo
import draw as d
from draw import (
    INK,
    MUT,
    LOW,
    BG,
    M,
    R,
    G,
    B,
    V,
    GRID,
    W,
    H,
    data,
    smooth,
    clip,
    polar,
    between,
    dot,
    circ,
    path,
    box,
    tag,
    link,
    arrow,
    text,
    node,
    label,
    run,
    curve,
)
from script import F, scenes

z = json.loads((F / "zoom.json").read_text())
counts = data["graph"]


def step(p, a=0.05, b=0.80):
    return smooth((p - a) / (b - a))


def banner(i, j, p):
    section = (
        "THE INPUT"
        if i == 1
        else "EIGHT VERTICES   /   SPECIAL CASE"
        if i <= 4
        else "THE GENERAL CONSTRUCTION   /   ONE-BIT INPUT"
    )
    text(67, 47, "LEAF   →   SMITH", 21, M, mono=True, align="l")
    text(340, 47, section, 19, MUT, mono=True, align="l")
    text(1530, 47, f"{i:02}  /  {len(scenes):02}", 20, MUT, mono=True, align="r")
    text(63, 108, scenes[i - 1][0], 51, INK, align="l", maxw=1230)
    for k in range(4):
        x = 1330 + 54 * k
        box(x, 103, 44, 7, GRID, 3)
        if j >= k:
            box(x, 103, 44 if j > k else 3 + 41 * p, 7, M, 3)
    text(67, 790, scenes[i - 1][j + 1].split("|")[0], 33, INK, align="l", maxw=1460)
    box(68, 833, 1464, 3, GRID, 1)
    box(68, 833, 1464 * (i - 1 + (j + p) / 4) / len(scenes), 3, M, 1)
    label(202, 863, "A worked example", MUT, 16)
    label(1368, 863, "Odd-degree SMITH", G, 16)


def leaf(x, y, w, active=1.0, radius=47):
    a, b = (x - w / 2, y), (x + w / 2, y)
    run([a, b], active, M, 6)
    for i, v in enumerate([a, b]):
        node(v, i, [G, M][i], radius, True)


def proposal(j, p):
    if j < 2:
        for k, x in enumerate([380, 1220]):
            v = (x, 440)
            node(v, k, [G, M][k], 57, True)
            label(x, 245, "input name", MUT)
            if j:
                for bit, y in [(1, 364), (0, 530)]:
                    tx = x + 220 if k else x - 220
                    t = (tx, y)
                    bad = bit == k and p > 0.49
                    arrow(v, t, R if bad else MUT, 4, 63)
                    node(t, bit, R if bad else B, 36)
                    if bad:
                        link((tx - 38, y + 38), (tx + 38, y - 38), R, 6)
        if not j:
            tag(800, 385, "first circuit    →    1", B, 400, 74, 32)
            tag(800, 495, "second circuit    →    0", V, 400, 74, 32)
        else:
            label(800, 389, "first proposal", B)
            label(800, 508, "second proposal", V)
        text(800, 657, ["Two possible names", "Keep only the other name"][j], 34)
    else:
        leaf(800, 435, 740, step(p, 0.04, 0.45) if j == 2 else 1, 62)
        for k, x in enumerate((430, 1170)):
            label(x, 272, ["given leaf", "other leaf"][k], [G, M][k], 24)
            tag(x, 593, ["one neighbor", "one neighbor"][k], MUT, 260)
        text(
            800,
            680,
            "0 proposes 1    ·    1 proposes 0"
            if j == 2
            else "leaf  →  tour  →  second tour  →  other leaf",
            32,
        )


def half(x, y, dx, dy, side=0):
    return [
        (x, y - dy),
        (x + dx * (1 if side else -1), y - dy),
        (x + dx * (1 if side else -1), y + dy),
        (x, y + dy),
    ]


def edges(v, mark=0, scale=1):
    for a, b in combinations(range(4), 2):
        if (a, b) == (0, 3):
            if mark > 0:
                link(v[a], v[b], G, 8 * scale, mark)
        else:
            link(v[a], v[b], LOW, 4 * scale)


def vertices(v, side=0, radius=31, annotated=True):
    for k, pt in enumerate(v):
        col = G if k in (0, 3) else INK
        if annotated:
            node(
                pt, "habs"[k] + ("′" if side else ""), col, radius, False, radius * 0.9
            )
        else:
            circ(pt, radius, col)


def route(v, bit):
    return [v[k] for k in ([0, 1, 2, 3] if not int(bit) else [0, 2, 1, 3])]


def single(j, p):
    if j < 3:
        v = half(734, 450, 424, 161)
        if not j:
            for k, (start, end) in enumerate(combinations(range(4), 2)):
                run(
                    [v[start], v[end]],
                    step(p, 0.14 + 0.034 * k, 0.29 + 0.034 * k),
                    G if (start, end) == (0, 3) else LOW,
                    5,
                )
        else:
            edges(v, 0)
            link(v[0], v[-1], G, 4, 0.85, True)
        if j:
            col = G if j == 1 else M
            run(route(v, j - 1), step(p, 0.11, 0.78), col, 9)
        else:
            dot(between(v[0], v[3], step(p, 0.37, 0.89)), G, 11)
        vertices(v, 0, 38)
        label(515, 212, "all six edges", MUT)
        label(
            1192,
            281,
            ["marked edge", "top first", "bottom first"][j],
            G if j < 2 else M,
        )
        text(1192, 387, ["h — s", "h → a → b → s", "h → b → a → s"][j], 42, INK)
        text(
            1192,
            489,
            ["h   hub      s   start", "a before b", "b before a"][j],
            30,
            MUT,
        )
        tag(
            1192,
            600,
            ["degree 3", "leaf 0", "leaf 1"][j],
            M if j == 2 else G,
            222,
            66,
            31,
        )
    else:
        for b, x in enumerate((581, 1360)):
            v = half(x, 427, 364, 140)
            edges(v, 1)
            run(
                route(v, b) + [v[0]],
                step(p, 0.04 + 0.27 * b, 0.61 + 0.27 * b),
                [G, M][b],
                8,
            )
            vertices(v)
            tag(x - 182, 660, f"leaf {b}", [G, M][b], 190, 56, 28)


def joined(x, y, scale, code=None, progress=1, cut=1, changed=False):
    L = half(x - 214 * scale, y, 326 * scale, 134 * scale)
    T = half(x + 214 * scale, y, 326 * scale, 134 * scale, 1)
    for v in (L, T):
        edges(v, 1 - clip(cut * 2), scale)
    for k in (0, 3):
        link(L[k], T[k], B, 6 * scale, clip(cut * 2 - 1))
    if code:
        a, b = [int(u) for u in code]
        left, right = route(L, a), route(T, b)
        if code == "00" and not changed:
            run(left + right[::-1] + left[:1], progress, G, 8 * scale, r=8 * scale)
        else:
            for v, bit in ((left, a), (right, b)):
                run(v, progress if bit else 1, M if bit else G, 8 * scale, r=7 * scale)
    for s, v in enumerate([L, T]):
        vertices(v, s, 31 * scale, scale > 0.6)
    return L, T


def splice(i, j, p):
    if i == 3:
        cut = [0, step(p, 0, 0.43), 1, 1][j]
        if j == 2:
            link((800, 210), (800, 635), V, 3, 1, True)
        L, T = joined(800, 433, 1, "00" if j == 3 else None, step(p, 0.05, 0.84), cut)
        if j == 2:
            for k in (0, 3):
                a, b = L[k], T[k]
                if k:
                    a, b = b, a
                dot(
                    between(
                        a, b, step(p, 0.05 + (k == 3) * 0.37, 0.45 + (k == 3) * 0.37)
                    ),
                    B,
                    10,
                )
        for s, x in enumerate([423, 1177]):
            label(x, 211, ["left half", "right half"][s], MUT)
        text(
            800,
            684,
            [
                "One mark in each half",
                "h joins h′     ·     s joins s′",
                "Two crossings are forced",
                "h  a  b  s  s′  b′  a′  h′  h",
            ][j],
            33,
            INK,
        )
    elif j < 2:
        code = "00" if not j and p < 0.19 else "01"
        joined(800, 430, 1, code, step(p, 0.19, 0.75) if not j else 1, changed=True)
        for b, x in zip(code, (420, 1180)):
            tag(x, 220, "route " + b, G if b == "0" else M, 192)
        if j:
            leaf(800, 665, 254, step(p), 33)
        else:
            text(800, 663, "Same left path     ·     new right path", 32)
    elif j == 2:
        for k, code in enumerate(data["pairs"]):
            x, y = 427 + 747 * (k % 2), 302 + 260 * (k // 2)
            joined(x, y, 0.41, code, 1)
            accent = G if not k else M
            tag(
                x,
                y + 105,
                code + "   " + ("supplied" if not k else "→  1"),
                accent,
                209,
                47,
                23,
                k == min(3, int(4 * p)),
            )
    else:
        leaf(377, 428, 381, 1)
        arrow((653, 428), (838, 428), MUT, 5)
        joined(1180, 428, 0.49, "01", step(p))
        label(377, 253, "both answers visible", G)
        label(1180, 253, "paths chosen by hand", M)
        text(800, 655, "How can we build the graph from the circuits alone?", 36)


def subdivision(j, p):
    if not j:
        for k, (x, s, t) in enumerate(
            [(353, "first circuit", "always 1"), (1247, "second circuit", "always 0")]
        ):
            label(x, 263, s, B)
            tag(x, 345, t, B, 224, 62, 29)
            arrow((x, 398), (x + (-1 if k else 1) * 158, 527), MUT)
        leaf(800, 548, 454, step(p), 52)
        text(800, 686, "Input file     one-edge.json", 28, MUT, mono=True)
        return
    u = step(p, 0.04, 0.65) if j == 1 else 1
    pts = [(139 + 165 * k, 409 + (61 if k % 2 else -61) * u) for k in range(9)]
    path(pts, LOW, 5)
    run(pts, step(p, 0.1, 0.75), M, 5)
    for k, v in enumerate(pts):
        if 0 < k < 8 and u == 0:
            continue
        node(
            v,
            k,
            G if not k % 2 else B,
            max(1, 32 * (u if 0 < k < 8 else 1)),
            k in (0, 8),
        )
        if k in (0, 8):
            text(v[0], v[1] - 89, "name " + str(k // 8), 24, G)
        if j > 1 and k % 2:
            tag(v[0], v[1] + 88, "color " + str(data["nodes"][k]["color"]), B, 136, 50)
        if j > 1 and k % 2 == 0:
            colors = ["0", "0, 1", "1, 2", "2, 0", "0"][k // 2]
            temporary = j == 3 and k in (0, 8) and 0.13 < p < 0.65
            tag(
                v[0],
                649,
                "{ " + ("0, 1" if temporary else colors) + " }",
                R if temporary else G,
                143,
                57,
                28,
            )
    if j == 1:
        text(800, 662, "Position in the path   ≠   original name", 30, MUT)
    else:
        label(800, 215, "choices at even positions", G)


def bits(j, p):
    raw = data["tapes"][1]
    if j == 3:
        headers = ["name or position", "choice", "before", "after"]
        rows = [
            ["name 0", "temporary 1", "yes", "no"],
            ["name 1", "temporary 1", "yes", "no"],
            ["position 4", "real 2", "yes", "yes"],
        ]
        d.table(
            202, 313, [350, 311, 265, 265], headers, rows, 85, 32, 0 if p < 0.5 else 2
        )
        text(800, 676, "The endpoints lose exactly one choice apiece.", 31, G)
        return
    label(800, 226, "name 1    /    position 8", G)
    for k, b in enumerate(raw[:11]):
        x = 290 + 102 * k
        focus = k == 1
        col = M if focus else G if not k else MUT
        box(x - 40, 278, 80, 93, col, 9, 0.21)
        if focus:
            box(x - 40, 278, 80, 93, col, 9, 1, 4)
        text(x, 325, b, 43, col, mono=True)
    if not j:
        arrow((392, 532), (392, 396), M, 5)
        tag(392, 589, "the name bit", M, 246, 65, 30)
        text(837, 503, "0    11000    00000", 37, INK, mono=True)
        text(837, 594, "color      first field      empty field", 29, MUT)
    elif j == 1:
        for r, (idx, total, desc, col) in enumerate(
            (
                (0, 120, "left tape  ·  120 bits", G),
                (120, 203, "right tape  ·  203 bits", B),
            )
        ):
            y = 480 + 134 * r
            label(800, y - 55, desc, col)
            for k, t in enumerate(raw[idx : idx + total]):
                box(
                    191 + k * 6,
                    y,
                    4,
                    39,
                    col if t == "1" else LOW,
                    1,
                    1 if k / total < step(p, 0.03 + 0.4 * r, 0.50 + 0.35 * r) else 0.1,
                )
            if r:
                box(186, y - 6, 14, 51, M, 3, 1, 2)
                text(294, 687, "x = 1", 23, M)
    else:
        tag(800, 441, "choice 1   ·   x = 1    y = 0", B, 483, 62, 27)
        for k, x in enumerate([480, 1120]):
            label(x, 537, ["before", "after"][k], MUT)
            ok = p > [0.32, 0.69][k]
            tag(
                x,
                626,
                ["YES", "NO"][k] if ok else "?",
                [M, R][k] if ok else MUT,
                265,
                78,
                40,
                ok,
            )
        arrow((691, 626), (909, 626), G, 5)


def switch(x, y, k, extent, scale=1):
    a, b, c, e = [
        (x + dx * scale, y + dy * scale)
        for dx, dy in [(-110, -75), (110, -75), (-110, 75), (110, 75)]
    ]
    top, bot = curve(a, b, 55 * scale), curve(c, e, -55 * scale)
    for arc in [top, bot]:
        path(arc, MUT, 6)
    if k == 0:
        run(top + [e] + bot[::-1][1:] + [a], extent, M, 7)
    elif k == 1:
        for idx, q in enumerate([top, bot]):
            run(q + [q[0]], clip(2 * extent - idx), R, 7)
    elif k == 2:
        run(top + [c] + bot[1:] + [a], extent, G, 7)
    for v in (a, b, c, e):
        circ(v, 13 * scale, INK)


def pairing(j, p):
    if not j or j == 2:
        k = -1 if not j else 2
        switch(800, 445, k, step(p, 0.02, 0.79), 1.50)
        if not j:
            for x in (635, 965):
                for y in (332.5, 557.5):
                    link((x, y), (x, 445), R, 5, 1 - step(p, 0.09, 0.49), True)
        label(
            800,
            699,
            ["two outside paths", "", "one connected route"][j],
            MUT if not j else G,
            23,
        )
    else:
        cols = 2 if j == 1 else 3
        for k in range(cols):
            x = 800 + ((k - (cols - 1) / 2) * (650 if cols == 2 else 476))
            label(x, 227, ["before", "after", "third pairing"][k], [M, R, G][k])
            switch(
                x, 438, k, step(p, 0.03 + k * 0.30, 0.42 + k * 0.30) if j == 1 else 1
            )
            tag(
                x,
                655,
                ["one loop", "two loops", "one loop"][k],
                [M, R, G][k],
                226,
                65,
                31,
            )


def plate(x, y, value, color, width, height, size, solid=False):
    box(x - width / 2, y - height / 2, width, height, BG, 9)
    tag(x, y, value, color, width, height, size, solid)


def zoom_ring(x, y, bit, p, offset=0):
    coords = [(x - 380 + 380 * k, y) for k in range(3)]
    a = z["second"] + offset
    for left, right in zip(coords, coords[1:]):
        link(left, right, LOW, 5)
    for idx, v in enumerate(coords):
        direction = -1 if idx == 0 else 1
        link(v, (v[0], y + direction * 90), MUT, 4, 1, True)
    for k in [0, 2]:
        direction = 1 if k else -1
        link(coords[k], (coords[k][0] + direction * 170, y), LOW, 4, 1, True)
        text(coords[k][0] + direction * 198, y, "…", 32, MUT)
    if bit is not None:
        k = 1 - bit
        run(coords[k : k + 2], step(p, 0.05, 0.62), M if bit else G, 10)
    for k, v in enumerate(coords):
        plate(*v, f"{a + k:,}", M if bit and k < 2 else INK, 205, 64, 26)
    if bit is not None:
        tag(
            x,
            y + 190,
            "first edge present   →   1" if bit else "first edge absent   →   0",
            M if bit else G,
            485,
            68,
            31,
        )


def inside(j, p):
    if j < 2:
        label(800, 225, "ring 2   /   actual vertex labels", B)
        bit = (1 if p > 0.38 else 0) if j else None
        zoom_ring(800, 421, bit, (p - 0.38) / 0.62 if bit else p / 0.38)
        if not j:
            text(
                800,
                638,
                "One ring for each bit    ·    Only three consecutive vertices shown",
                29,
            )
    elif j == 2:
        label(800, 227, "root ring   /   local view", B)
        root = z["public"]
        v = [(224 + 288 * k, 426) for k in range(5)]
        path(v, LOW, 7)
        run(v[1:4], step(p, 0.07, 0.57), M, 10)
        for k, t in enumerate(v):
            plate(*t, f"{root + k - 2:,}", G if k == 2 else INK, 169, 71, 32, k == 2)
        arrow((800, 564), (800, 492), G)
        text(800, 638, "The public comparison", 33, G)
    else:
        L, A, T = (180, 289), (511, 289), (852, 289)
        U, VV, Q = (511, 477), (854, 477), (1260, 477)
        Hh, S = (511, 638), (1031, 638)
        path([L, A, T], M, 8)
        link(A, U, R, 5, 1, True)
        link(U, VV, M, 8)
        link(VV, Q, M, 8)
        link(VV, Hh, LOW, 3, 1, True)
        run([Q, VV, U, Hh], step(p, 0.12, 0.68), M, 8)
        run([Hh, S], step(p, 0.60, 0.91), G, 8)
        for v, k in [
            (L, z["public"] - 1),
            (A, z["public"]),
            (T, z["public"] + 1),
            (U, z["port"]),
            (VV, z["mate"]),
            (Q, z["owner"]),
            (Hh, z["hub"]),
            (S, z["start"]),
        ]:
            plate(*v, f"{k:,}", G if v in (A, Hh, S) else INK, 213, 63, 26)
        label(511, 207, "root", M)
        label(316, 385, "omitted", R)
        label(270, 638, "hub", G)
        label(1262, 638, "start", G)
        text(1260, 294, "Local view", 32, INK)
        text(1260, 360, "Other edges omitted", 26, MUT)


def finish(j, p):
    if j == 2:
        label(800, 228, "right half    /    ring 2    /    global labels", M)
        zoom_ring(800, 420, 1, p, z["offset"])
        return
    if j == 3:
        leaf(800, 315, 437, step(p), 48)
        for k, code in enumerate(data["pairs"]):
            x = 326 + 316 * k
            tag(x, 499, code, G if k == 0 else M, 210, 80, 42, k == min(3, int(4 * p)))
            text(x, 609, "supplied" if not k else "leaf 1", 31, G if not k else M)
        text(800, 696, "All four tours checked against the generated graph", 26, MUT)
        return
    if not j:
        label(800, 224, "two tours of the same marked graph", MUT)
    else:
        label(800, 224, "two identical halves   /   supply 00", MUT)
    change = step(p, 0.1, 0.48) if j else 0
    for k, x in enumerate((490, 1110)):
        route_pts = [
            polar(x, 442, 151, -pi / 2 + (1 if k else -1) * pi * q / 40)
            for q in range(41)
        ]
        c = M if k and not j else G
        run(route_pts, step(p, 0.07, 0.71), c, 7)
        link(route_pts[0], route_pts[-1], G, 7, 1 - change)
        for u in (0, -1):
            if j and not k:
                link(route_pts[u], (1110, route_pts[u][1]), B, 6, change)
            node(route_pts[u], "s" if u else "h", c, 26)
        text(x + (-71 if not k else 71), 445, "1" if not j and k else "0", 50, c)
    text(800, 424, "each arc represents", 26, MUT)
    text(800, 477, "a spanning path", 29, INK)
    text(
        800,
        676,
        f"{counts['ordinary_vertices' if j else 'marked_vertices']:,} vertices",
        32,
        G,
    )


def frame(i, j, p):
    surf = cairo.ImageSurface(cairo.FORMAT_RGB24, W, H)
    d.c = cairo.Context(surf)
    d.c.set_source_surface(d.back, 0, 0)
    d.c.paint()
    d.c.scale(W / 1600, H / 900)
    d.c.set_line_cap(cairo.LINE_CAP_ROUND)
    d.c.set_line_join(cairo.LINE_JOIN_ROUND)
    banner(i, j, p)
    if i in (3, 4):
        splice(i, j, p)
    else:
        {
            1: proposal,
            2: single,
            5: subdivision,
            6: bits,
            7: pairing,
            8: inside,
            9: finish,
        }[i](j, p)
    return surf
