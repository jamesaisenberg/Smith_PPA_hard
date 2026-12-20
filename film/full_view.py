"""Camera moves over the accumulated projections, with explicit local redraws."""

import json
import os
from pathlib import Path
from math import cos, sin, tau
from functools import lru_cache
import cairo
import draw as d
from draw import (
    W,
    H,
    G,
    M,
    INK,
    B,
    R,
    LOW,
    MUT,
    GRID,
    link,
    run,
    arrow,
    path,
    dot,
    tag,
    box,
    circ,
    text,
    label,
    smooth,
    clip,
    between,
    polar,
)
from worked import plate, zoom_ring
from script import F, scenes

folder = Path(os.getenv("SMITH_DATA", F / "build-atlas" / "data"))
layout = json.loads((folder / "layout.json").read_text())
meta = json.loads((folder / "structure.json").read_text())
rows = json.loads((folder / "scaling.json").read_text())
z = json.loads((F / "zoom.json").read_text())
changed = [
    b
    for b, m, a, e, x, y, r in layout
    if meta["given_bits"][b - 1] != meta["alternative_bits"][b - 1]
]
assert len(changed) == 24
assert sum(e - a for b, m, a, e, x, y, r in layout if b in changed) == 396408
assert meta["public"] == z["public"]
assert layout[1][2] == z["second"]
dark = "07111E"
blue = "A2A9FF"


@lru_cache(None)
def source(name):
    return cairo.ImageSurface.create_from_png(str(folder / (name + ".png")))


def camera(name, focus, scale, window=(64, 165, 1472, 576)):
    x, y, w, h = window
    c = d.c
    c.save()
    c.rectangle(x, y, w, h)
    c.clip()
    d.pen(dark)
    c.paint()
    c.translate(x + w / 2, y + h / 2)
    c.scale(scale, scale)
    c.translate(-focus[0], -focus[1])
    c.set_source_surface(source(name), 0, 0)
    c.get_source().set_filter(cairo.FILTER_GOOD)
    c.paint()
    c.restore()

    def place(u, v):
        return (x + w / 2 + scale * (u - focus[0]), y + h / 2 + scale * (v - focus[1]))

    return place


def legend(x, y, items, dy=85):
    for i, (col, t) in enumerate(items):
        circ((x, y + i * dy), 7, col)
        text(x + 22, y + i * dy, t, 28, col, align="l", maxw=590)


def badge(x, y, s, col=G, w=456, size=24):
    plate(x, y, s, col, w, 55, size)


def overview(j, p):
    if j == 3:
        q = camera("adjacency-1024", (512, 512), 0.531, (89, 165, 670, 576))
        for v in [z["start"], z["hub"]]:
            for a, b in [(v, v + z["offset"]), (v + z["offset"], v)]:
                center = q(1024 * a / (2 * z["offset"]), 1024 * b / (2 * z["offset"]))
                circ(center, 12, G, smooth((p - 0.47) * 3), 3)
        label(1138, 253, "adjacency matrix", B)
        legend(
            884,
            351,
            [
                (INK, "One axis for each endpoint"),
                (M, "Brighter means more edges"),
                (G, "Two crossings, each drawn twice"),
            ],
            95,
        )
        text(1150, 655, "119,080,180 undirected edges", 27, MUT)
        return
    u = smooth((p - 0.07) / 0.77)
    scale = [0.244 + 0.021 * u, 0.265 * (1 + 1.75 * u), 0.73 - 0.45 * u][j]
    pos = camera("all-edges", (2176, 1024), scale)
    if j == 0:
        badge(800, 211, "68,046,004 vertices", INK, 329, 26)
        badge(800, 692, "119,080,180 edges", G, 330, 26)
    elif j == 1:
        for k, y in enumerate([838, 1210]):
            a, b = pos(2018, y), pos(2333, y)
            tag(
                800,
                a[1] + (-48 if not k else 48),
                ["hub to hub", "start to start"][k],
                G,
                216,
                45,
                23,
            )
            if (p < 0.5) == (not k):
                dot(between(a, b, clip(p * 2 - k)), G, 10)
        badge(800, 449, "the two-edge cut", INK, 283, 25)
    else:
        v = pos(2018, 838)
        u = pos(
            1024 + 751 * cos(tau * 110532 / 17011176),
            1024 + 751 * sin(tau * 110532 / 17011176),
        )
        if p > 0.12:
            run([v, u], smooth((p - 0.12) / 0.6), G, 5)
        badge(800, 686, "one crossing   +   one spoke", G, 420, 24)


def amounts(j, p):
    if not j:
        q = camera("half", (1024, 1024), 0.278, (88, 166, 680, 575))
        parts = [
            (G, "Main ring", "11,990,162"),
            (M, "323 storage rings", "5,021,662"),
            (B, "Wire vertices", "17,011,176"),
            (blue, "Start and hub", "2"),
        ]
        for k, (color, name, count) in enumerate(parts):
            y = 295 + 86 * k
            active = k == min(3, int(p * 4))
            text(848, y, name, 28, color, align="l")
            text(1490, y, count, 30, color, mono=True, align="r")
            if active and k != 1:
                if k == 3:
                    for yy in (1210, 838):
                        circ(q(2018, yy), 11, color, 1, 3)
                else:
                    circ(q(1024, 1024), 0.278 * (932 if k == 0 else 751), color, 1, 4)
            elif active:
                for bit, _, _, _, x, y, r in layout:
                    circ(q(x, y), r * 0.278, color, 0.86, 1.4)
        label(1167, 218, "vertices in one half", MUT)
        link((845, 606), (1495, 606), LOW, 2)
        text(848, 655, "Total", 31, INK, align="l")
        text(1490, 655, "34,023,002", 32, INK, align="r", mono=True)
    elif j == 1:
        for k in range(323):
            a, b = divmod(k, 19)
            color = G if k < 29 else M if k < 320 else B
            box(
                154 + b * 31, 232 + a * 27, 23, 20, color, 3, 1 if k / 323 < p else 0.21
            )
        label(1119, 235, "by purpose    /    both tapes", MUT)
        legend(
            868,
            335,
            [
                (G, "29 bits for the two records"),
                (M, "291 intermediate results"),
                (B, "3 control bits"),
            ],
        )
        text(1144, 645, "323 bits  →  323 storage rings", 34)
    elif j == 2:
        for k in range(25):
            for q in range(25):
                box(
                    184 + k * 26,
                    214 + q * 19,
                    21,
                    15,
                    G if q == k else M,
                    2,
                    1 if q < 25 * p else 0.17,
                )
        text(502, 709, "Schematic   ·   each row represents a step", 22, MUT)
        label(1185, 290, "repeated checks", G)
        text(1185, 397, "323 bits + 1 public step", 34)
        text(1185, 491, "202,122 blocks", 45, M)
        text(1185, 593, "604,307 bit reads", 30, MUT)
    else:
        label(800, 237, "program commands", MUT)
        total = rows[0]["commands"]
        x = 174
        for k, (name, v) in enumerate(rows[0]["costs"].items()):
            width = 1252 * v / total
            col = [B, M, G][k]
            box(x, 310, width, 63, col, 1, 0.92)
            x += width
            text(
                390 + 410 * k, 473, ["guard", "boundary", "main condition"][k], 30, col
            )
            text(390 + 410 * k, 549, f"{v:,}", 39, col, mono=True)
        arrow((1424, 445), (1424, 387), G, 3)
        text(800, 674, "2 × 5,995,080 + 2   =   11,990,162 positions", 38, INK)


def wire(j, p):
    if j == 0:
        a = polar(1024, 1024, 932, tau * z["public"] / z["start"])
        u = smooth((p - 0.05) / 0.85)
        scale = 0.265 * 24**u
        q = camera("half", between((1024, 1024), a, 1 - (1 - u) * 0.265 / scale), scale)
        v = q(*a)
        circ(v, 27, G, 1, 3)
        dot(v, G, 7)
        badge(800, 222, "public comparison    ·    84,141", G, 468)
        badge(800, 682, "many locations per pixel", MUT, 394)
        return
    if j == 1:
        label(800, 221, "main ring    /    consecutive labels", MUT)
        v = [(166 + 211 * k, 411) for k in range(7)]
        path(v, LOW, 5)
        run(v[2:5], smooth(p * 1.7), M, 9)
        for k, (x, y) in enumerate(v):
            plate(
                x,
                y,
                f"{z['public'] + k - 3:,}",
                G if k == 3 else INK,
                147,
                60,
                28,
                k == 3,
            )
        link((799, 446), (799, 577), R, 5, 1, True)
        badge(799, 606, f"{z['port']:,}", B, 197)
        text(1038, 523, "omitted", 27, R)
        text(800, 696, "The hole keeps both adjacent ring edges.", 27, INK)
        return
    pts = [(202, 322), (573, 322), (969, 322), (1366, 322)]
    hub = (573, 581)
    path(pts[1:], M, 7)
    link(pts[0], pts[1], R, 5, 1, True)
    link(hub, pts[2], LOW, 4, 1, True)
    run([pts[3], pts[2], pts[1], hub], smooth(p * 1.46) if j == 2 else 1, M, 8)
    for k, (loc, name) in enumerate(
        zip(pts, ["public", "first port", "second port", "ring for x"])
    ):
        label(loc[0], 225, name, [G, B, B, M][k])
        badge(
            *loc,
            f"{z[['public', 'port', 'mate', 'owner'][k]]:,}",
            [G, B, B, M][k],
            219,
            27,
        )
    label(315, 581, "hub", G, 21)
    if j == 2:
        text(1110, 602, "Wire reaches bit 121", 31, INK)
        text(1110, 665, "Other attachments omitted", 25, MUT)
    else:
        start = (1120, 581)
        if p < 0.47:
            link(hub, start, G, 6)
            label(1118, 486, "start", G)
            badge(*start, f"{z['start']:,}", G, 221)
            text(800, 696, "Intermediate graph    ·    mark present", 29)
        else:
            run([hub, start], smooth((p - 0.47) * 2.7), G, 7)
            label(1120, 486, "other hub", G)
            badge(*start, f"{z['offset'] + z['hub']:,}", G, 221)
            text(800, 696, "Final graph    ·    cross between hubs", 29)
    badge(*hub, f"{z['hub']:,}", G, 222)


def bit(j, p):
    x, y, r = layout[1][4:]
    v = (4351 - x, y)
    if not j:
        scale = 0.26 * 44 ** smooth(p)
        q = camera(
            "all-edges",
            between((2176, 1024), v, 1 - (1 - smooth(p)) * 0.26 / scale),
            scale,
        )
        radius = max(15, scale * r)
        center = q(*v)
        circ(center, radius, G, 1, 3)
        if scale > 1.6:
            circ(center, radius - 3, M, 1, 2)
        badge(800, 226, "right half    /    storage ring 2", G, 481)
        badge(800, 689, "20,358 vertices on this ring", MUT, 424)
    elif j == 1:
        q = camera("all-edges", v, 11.44)
        circ(q(*v), r * 11.44, M, 1, 4)
        circ(q(*v), r * 11.44 - 9, dark, 0.55)
        dot(q(v[0] - r, y), G, 12)
        badge(800, 221, "first vertex   ·   right half", G, 416)
        text(800, 452, "46,089,343", 37, INK, mono=True)
        badge(800, 692, "12,066,341   +   34,023,002   =   46,089,343", G, 726)
    else:
        label(800, 226, "right half    /    first three vertices of ring 2", B)
        zoom_ring(
            800,
            420,
            0 if j == 2 or p < 0.19 else 1,
            p if j == 2 else clip((p - 0.19) / 0.73),
            z["offset"],
        )
        text(
            800,
            690,
            "00   ·   supplied" if j == 2 else "01   ·   alternative",
            30,
            G if j == 2 else M,
        )


def scaling(j, p):
    if not j:
        scale = 11.44 / 44 ** smooth(p * 1.25)
        v = (4351 - layout[1][4], layout[1][5])
        q = camera(
            "all-edges",
            between((2176, 1024), v, 1 - smooth(p * 1.25) * 0.26 / scale),
            scale,
        )
        for k, (b, m, a, e, x, y, r) in enumerate(layout):
            if b in changed:
                u, v = q(4351 - x, y)
                if 96 < u < 1503 and 201 < v < 706:
                    circ((u, v), max(6, r * scale), G, 1, 2.2)
        badge(800, 215, "24 rings change phase", G, 338)
        badge(800, 692, "396,408 edges change membership", INK, 518)
    elif j < 3:
        d.table(
            102,
            259,
            [265, 257, 485, 401],
            ["NAME BITS", "TAPE BITS p", "VERTICES", "VERTICES / p²"],
            [
                [
                    r["n"],
                    f"{r['p']:,}",
                    f"{r['vertices']:,}",
                    f"{r['vertices'] / r['p'] ** 2:.1f}",
                ]
                for r in rows
            ],
            59,
            26,
            min(5, int(p * 6)),
        )
        text(
            800,
            704,
            "Two constant proposals    ·    one nonisolated edge"
            if j == 1
            else "Double the tape length    →    roughly four times as many vertices",
            28,
            M if j == 2 else MUT,
        )
    else:
        from worked import joined

        joined(405, 442, 0.526, "01", smooth(p))
        camera("all-edges", (2176, 1024), 0.169, (771, 188, 761, 502))
        label(405, 252, "shortcut for this input", MUT)
        label(1151, 252, "general construction", MUT)
        text(405, 638, "8 vertices", 32, G)
        text(1151, 638, "68,046,004 vertices", 32, M)


def frame(i, j, p):
    surf = cairo.ImageSurface(cairo.FORMAT_RGB24, W, H)
    d.c = cairo.Context(surf)
    d.c.set_source_surface(d.back, 0, 0)
    d.c.paint()
    d.c.scale(W / 1600, H / 900)
    d.c.set_line_cap(cairo.LINE_CAP_ROUND)
    d.c.set_line_join(cairo.LINE_JOIN_ROUND)
    caption = scenes[i - 1][1 + j].split("|")[0]
    text(66, 49, "SMITH    /    FULL GRAPH", 21, M, mono=True, align="l")
    text(1534, 49, f"{i:02}   /   {len(scenes):02}", 21, MUT, mono=True, align="r")
    text(66, 110, scenes[i - 1][0], 50, INK, align="l", maxw=1240)
    for k in range(4):
        x = 1330 + 54 * k
        box(x, 102, 43, 8, GRID, 3)
        if j >= k:
            box(x, 102, 43 if j > k else 3 + 40 * p, 8, M, 3)
    text(68, 790, caption, 33, INK, align="l", maxw=1450)
    box(68, 832, 1464, 3, GRID, 1)
    box(68, 832, 1464 * (i - 1 + (j + p) / 4) / len(scenes), 3, M, 1)
    text(68, 864, "ONE-BIT LEAF", 16, G, mono=True, align="l")
    text(
        1531,
        864,
        "68,046,004 VERTICES    /    119,080,180 EDGES",
        16,
        MUT,
        mono=True,
        align="r",
    )
    d.c.save()
    d.c.rectangle(64, 165, 1472, 576)
    d.c.clip()
    [overview, amounts, wire, bit, scaling][i - 1](j, clip((p - 0.025) / 0.88))
    d.c.restore()
    return surf
