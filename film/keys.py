"""Compose the main film from the diagrams and the explanatory scenes."""

from chapters import chapters
from math import pi, sin, cos
from draw import (
    M,
    G,
    MUT,
    INK,
    B,
    R,
    LOW,
    smooth,
    clip,
    between,
    label,
    tag,
    text,
    note,
    link,
    path,
    arrow,
    node,
    run,
    kfour,
    plan,
    triple,
    intro,
    records,
    logic,
    physical,
    close,
    data,
)


def route_map(k):
    for m, name in enumerate(["leaf", "change", "marked tour", "pair of tours"]):
        x = 258 + 360 * m
        tag(x, 234, name, M if k == m else MUT, 265, 57, 25, k == m)
        if m < 3:
            arrow((x + 146, 234), (x + 214, 234), LOW, 3)


def goal(j, p):
    if not j:
        route_map(0)
        for k, x in enumerate((280, 800, 1320)):
            tag(
                x,
                464,
                ["graph + tour", "SMITH solver", "any other tour"][k],
                (G, B, M)[k],
                345,
                101,
                31,
                k == 1,
            )
            if k < 2:
                run([(x + 176, 464), (x + 344, 464)], clip(2 * p - k), M, 5)
        text(800, 644, "Can we recover an unknown leaf from every answer?", 36)
    elif j == 1:
        route_map(2)
        node((364, 488), "0", G, 61, True)
        for n, y in enumerate([392, 585]):
            arrow((427, 488), (811, y), LOW, 5)
            tag(
                1000,
                y,
                ["supplied tour", "another tour"][n],
                G if not n else R,
                347,
                75,
                32,
            )
            if n:
                arrow((1187, y), (1313, 493), R, 5)
        node((1360, 452), "0", R, 60, True)
        text(800, 695, "The solver could return the very same leaf.", 29, R)
    elif j == 2:
        route_map(2)
        for b, x in enumerate([435, 1165]):
            kfour(x, 474, [1, 2, 3, 4] if not b else [1, 2, 4, 3], p, M)
            link((x - 100, 337), (x + 100, 337), G, 9)
        text(
            800,
            672,
            "Evenly many leaves    ·    evenly many tours through the mark",
            30,
        )
    else:
        plan(3, p)


def rotations(j, p):
    if not j:
        for b, x in enumerate([405, 1195]):
            kfour(x, 451, [1, 2, 3, 4] if not b else [1, 2, 4, 3], clip(2 * p - b), M)
            link((x - 100, 314), (x + 100, 314), G, 10)
            label(x, 227, ["first tour", "second tour"][b], MUT)
        text(800, 452, str(1 + int(p > 0.5)), 68, G)
        text(
            800,
            680,
            "Smith  ·  degree three         Thomason  ·  all degrees odd",
            30,
            INK,
        )
    elif j in [1, 2]:
        close(25, j, p)
    else:
        for b, x in enumerate([396, 1204]):
            label(x, 224, ["path 1 2 3 4", "path 1 2 4 3"][b], MUT)
            kfour(
                x,
                444,
                [1, 2, 3, 4] if not b else [1, 2, 4, 3],
                1,
                G if not b else M,
                False,
            )
        run([(630, 444), (970, 444)], p, M, 6)
        node((630, 444), "2", G, 34, True)
        node((970, 444), "2", M, 34, True)
        label(800, 359, "pivot at 2", B)
        text(800, 661, "One available move at each path    ·    two unpaired ends", 30)


def compare(j, p):
    if not j:
        from worked import pairing

        pairing(j, p)
    else:
        for k in range(3):
            triple(
                300 + 500 * k,
                446,
                k,
                clip(2 * p - max(0, k - 1)) if j == 2 else p,
                k == 0 or j > 1,
            )
        if j == 1:
            note(800, 710, "The gray outside paths remain fixed.", MUT, 1050)
        if j == 3:
            note(
                800,
                710,
                "The third succeeds exactly when before and after disagree.",
                G,
                1250,
            )


def request(j, p):
    if j == 0:
        for k, x in enumerate([410, 1190]):
            label(x, 255, "two neighbors" if not k else "one neighbor", MUT, 23)
            node((x - 173, 447), "u", G, 42)
            for m, y in enumerate([360, 546]):
                real = not k or not m
                a, b = (x - 122, 447), (x + 87, y)
                link(a, b, M if real else R, 5, 1, not real)
                if real:
                    node((x + 125, y), m, M, 36)
                elif p > 0.4:
                    tag(x + 187, y, "temporary", R, 197)
        text(800, 672, "At a leaf, the second choice has nowhere to go.", 32, G)
    elif j == 1:
        plan(1, p)
    elif j == 2:
        label(800, 236, "one fixed request", G)
        tag(800, 340, "this leaf    ·    second choice", G, 655, 82, 33)
        for b, x in enumerate((466, 1134)):
            label(x, 491, ["before", "after"][b], MUT)
            col = [M, R][b]
            tag(
                x,
                600,
                ["YES", "NO"][b] if p > [0.37, 0.66][b] else "?",
                col,
                269,
                76,
                40,
            )
        arrow((687, 600), (913, 600), M, 5)
    else:
        plan(2, p)


def threat(j, p):
    route_map(1 if j != 3 else 2)
    if j == 0:
        tag(372, 462, "proposed neighbor", B, 395, 80, 33)
        tag(1228, 462, "proposes us back?", B, 395, 80, 33)
        run([(582, 462), (1018, 462)], clip(p * 1.8), M, 6)
        arrow((1018, 505), (582, 505), M, 5, 0, clip(2 * p - 1))
        text(800, 650, "What happens when a bookkeeping test changes?", 34)
    else:
        for k, x in enumerate([305, 635, 965, 1295]):
            private = k >= 2
            col = R if private else G
            label(x, 373, "private" if private else "leaf", col)
            tag(
                x,
                485,
                ["tour 0", "tour 1", "extra tour", "extra tour"][k]
                if j == 1
                else ["leaf 0", "leaf 1", "bit = 0", "bit = 1"][k],
                col,
                242,
                71,
                30,
            )
            if j == 3 and private:
                link(
                    (x - 127, 537),
                    between((x - 127, 537), (x + 127, 433), clip(2 * p)),
                    R,
                    7,
                )
        if j > 1:
            link((1097, 485), (1163, 485), R, 4)
        text(
            800,
            650,
            [
                "",
                "An extra pair leaves the count even.",
                "Change partners differ in just one bit.",
                "The solver must have no private exit.",
            ][j],
            34,
        )


def count(j, p):
    label(800, 225, "one fixed assignment   /   a leaf asks for color 1", G)
    tag(
        800,
        315,
        "left tape fixed     ·     x = 1     ·     y = 0     ·     other right bits zero",
        G,
        1150,
        63,
        27,
    )
    if j == 0:
        for k, value in enumerate(data["tapes"][1][:19]):
            tag(
                224 + 64 * k,
                494,
                value,
                M if k == 1 else MUT,
                47,
                55,
                27,
                k == int(p * 19),
            )
        note(800, 635, "First 19 bits on the left tape", MUT, 1144)
        return
    for k, val in enumerate([False, True, True, False, False]):
        x = 192 + 304 * k
        above = k == 1 or k == 3
        if k:
            col = G if above else LOW
            arrow((x - 222, 520), (x - 82, 520), col, 4)
            label(
                x - 152,
                423,
                ["", "choice", "selection", "public", "writes"][k],
                col if above else MUT,
                18,
            )
            if above and j >= 2:
                label(x - 152, 610, "flip", G)
        tag(
            x,
            520,
            ("yes" if val else "no") if j >= 2 or p + 0.05 > k * 0.18 else "?",
            M if val else R,
            133,
            66,
            32,
        )
    if j == 3:
        text(
            800,
            686,
            "x = 0 also flips at the choice step. Block both private changes.",
            29,
        )
    elif j == 2:
        text(800, 686, "Two flips    ·    one public change", 32, G)


def intermediate(j, p):
    if j == 3:
        label(800, 242, "three possibilities for the outside paths", MUT, 22)
        for k, x in enumerate((315, 800, 1285)):
            y = 445
            tag(
                x,
                y,
                ["earlier read", "write target", "later read"][k],
                (B, G, M)[k],
                292,
                86,
                29,
            )
            if k != 1:
                a, b = (x - 125, y + 113), (x + 125, y + 113)
                arrow(*((a, b) if k == 2 else (b, a)), (B, G, M)[k], 5)
        text(800, 682, "The guard never reads its own target.", 31)
        return
    label(800, 239, "does the private comparison pass?", MUT, 23)
    cases = [
        ["yes", "?", "?", "?", "yes"],
        ["yes", "yes", "no", "yes", "yes"],
        ["yes"] * 5,
    ][j]
    for k, v in enumerate(cases):
        x = 212 + k * 294
        if k:
            col = R if j == 1 and k in (2, 3) else LOW
            link((x - 211, 449), (x - 83, 449), col, 5)
            if col == R:
                label(x - 147, 558, "flip", R)
        if k in (0, 4):
            label(x, 337, f"bit = {int(k == 4)}", G)
        tag(
            x,
            449,
            v,
            {"yes": M, "no": R, "?": MUT}[v],
            158,
            75,
            31,
            k == min(4, int(p * 5)),
        )
    text(
        800,
        662,
        [
            "The two endpoints agree.",
            "A dip in the middle creates two unwanted exits.",
            "The test must stay constant all the way across.",
        ][j],
        33,
    )


def splice(j, p):
    if j > 0:
        close(23, j, p)
        return
    for k, x in enumerate([455, 1145]):
        v = [
            (
                x + (-1 if not k else 1) * 150 * sin(t * pi / 40),
                439 - 162 * cos(t * pi / 40),
            )
            for t in range(41)
        ]
        path(v, M, 7)
        link(v[0], v[-1], G, 8, 1 - smooth((p - 0.36) * 8))
        if not k:
            for n, t in enumerate([0, -1]):
                link(
                    v[t],
                    between(v[t], (1145, v[t][1]), smooth((p - 0.48 - 0.09 * n) * 6)),
                    B,
                    7,
                )
        for a, s in [(v[0], "h"), (v[-1], "s")]:
            node(a, s, G, 31)
    label(800, 211, "two identical marked graphs", MUT)
    text(
        800,
        434,
        "remove the marks" if p < 0.51 else "two crossings",
        31,
        G if p < 0.51 else B,
    )
    text(
        800,
        688,
        "Each arc denotes a spanning path.    ·    Doubling attributed to Leder",
        26,
        MUT,
    )


def conclusion(j, p):
    if j in (0, 3):
        close(25, j, p)
    elif j == 1:
        close(23, 2, p)
    else:
        close(23, 3, p)


custom = dict(
    rotations=rotations,
    goal=goal,
    splice=splice,
    compare=compare,
    request=request,
    threat=threat,
    count=count,
    intermediate=intermediate,
    conclusion=conclusion,
)
groups = [
    (intro, {"tour": 1, "leaf": 3, "colors": 4}),
    (records, {"path": 5, "loss": 6, "records": 7}),
    (logic, {"bits": 8, "tapes": 9, "target": 10}),
    (
        physical,
        {
            "read": 13,
            "blocks": 14,
            "root": 15,
            "hub": 16,
            "hole": 17,
            "children": 18,
            "ordinary": 19,
        },
    ),
    (close, {"chord": 20, "extension": 21, "decode": 22, "cost": 24}),
]


def diagram(i, j, p):
    name = chapters[i - 1][1]
    if name in custom:
        return custom[name](j, p)
    for routine, indices in groups:
        if name in indices:
            return routine(indices[name], j, p)
    raise ValueError(name)
