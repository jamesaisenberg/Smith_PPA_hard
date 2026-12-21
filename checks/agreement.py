"""Compare the one-edge instance, article, Lean module inventory and film sources.

Run with Python 3.10+ and assertions on. Pass --media SITE to also verify
the rendered films in a Pages build with ffprobe.
"""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True


def check_graph(compiler, circuit, site):
    sys.path.insert(0, str(compiler))
    from compact_graph import compile_packed
    from darts import normalize, recover
    from records import EXAMPLE
    from selector import ShortRoutes as Root

    js = (site / "explorer/graph.js").read_text().strip()
    data = json.loads(js.removeprefix("const G=").removesuffix(";"))
    ref_edges = list(zip(data["edges"][::2], data["edges"][1::2], strict=True))
    assert len(ref_edges) == 122216
    for label, spec in [
        ("explorer", EXAMPLE),
        ("circuit-code", json.loads(circuit.read_text())),
    ]:
        p, fallback = normalize(spec)
        assert fallback is None
        root = Root(p)
        g = compile_packed(p)
        assert p.width == len(g.children) == 127
        assert (p.A, p.T, p.x, p.y) == (65, 66, 67, 68)
        assert (
            list(g.public) == [124]
            and len(root.moves) == 39 * p.width + 95 * (2 * p.n) + 47 == 5190
        )
        assert root.read_counts == (508, 10)
        assert data["rings"] == list(map(list, sorted(g.children)))
        assert data["rings"][67] == [68, 84, 17635, 17749]
        assert data["rings"][1][3] - data["rings"][1][2] == 66
        assert list(g.ports) == data["ports"] and g.ports[17934 - g.hub] == 124
        assert [(u, v) for u, v in map(sorted, g.edges(False))] == ref_edges
        assert g.order == 34992 and g.hub == 17749 and len(g.ports) == 17243
        for name, flags in [("0", (1, 0, 1, 0)), ("1", (1, 1, 1, 0))]:
            bits = p.endpoint(name)[1]
            assert tuple(bits[64:68]) == flags
            assert "".join(map(str, bits)) == data["phases"][name]
        for pair in ["01", "10", "11"]:
            tour = g.tour(False, *(p.endpoint(i) for i in pair))
            assert recover(p, fallback, g.check(False, tour)) == "1"
        print(label, "— matching graph, tape, ports, rings, and three decodings")
    for n in (0, 1, 2):
        spec = {"width": n, "neighbors": [{"outputs": [False] * n}] * 2}
        p, fallback = normalize(spec)
        assert fallback == "0" * n
        g = compile_packed(p)
        other = g.tour(False, p.endpoint("0"), p.endpoint("1"))
        assert recover(p, fallback, g.check(False, other)) == "0" * n
    print("Even-degree fallback passed at widths 0, 1 and 2")


def check_tables(site):
    import joint
    import selector

    tex = (site / "paper/smith.tex").read_text()
    for key in "BIJ":
        row = next(s for s in tex.splitlines() if s.strip().startswith(key + "={}&"))
        assert getattr(selector, key) == [
            tuple(map(int, t)) for t in re.findall(r"\((\d+),(\d+)\)", row)
        ]
    assert "".join(f"({a},{b})" for a, b in joint.INTERNAL) in tex
    assert ",\\ ".join(map(str, joint.SITES)) in tex
    assert ",".join(map(str, joint.READ)) in tex.replace(" ", "")
    assert "center from old to new is $(4,5)$" in tex and selector.CENTER == (4, 5)
    assert joint.N == 34 and joint.TIPS == (11, 17)
    assert "entry $0$ and chord $(11,17)$" in tex
    for fact in (
        "p=127",
        "M=508",
        "L=5190",
        "r=17749",
        "$69984$",
        "$122216$",
        "$17243$",
    ):
        assert fact in tex, fact
    print(
        "Article and Python agree on selector words, center, base ring, read order and counts"
    )


def check_lean(lean):
    modules = {
        f.relative_to(lean).with_suffix("").as_posix().replace("/", ".")
        for f in [*lean.glob("*.lean"), *(lean / "SmithOdd").rglob("*.lean")]
        if not {"checks", ".lake"} & set(f.relative_to(lean).parts)
    }
    log = (lean / "checks/replay-all.log").read_text()
    assert set(re.findall(r"^replaying (\S+)", log, re.M)) == modules
    assert len(modules) == 319
    print("All 319 source modules occur in the recorded replay inventory")


def words(s):
    # Compare words after removing script annotations, punctuation and wrapping.
    return re.findall(r"[A-Za-z0-9]+", s)


def check_film(d, stem, track, score, md, srt, script, fps, media):
    movie = (media or d) / ("SMITH-" + stem + ".mp4")
    if media:
        info = json.loads(
            subprocess.check_output(
                [
                    "ffprobe",
                    "-v",
                    "error",
                    "-show_chapters",
                    "-show_streams",
                    "-of",
                    "json",
                    str(movie),
                ]
            )
        )
        assert info["streams"][0]["avg_frame_rate"] == str(fps) + "/1"
    rows = (d / (script + ".txt")).read_text().strip().split("\n\n")
    assert len(rows) == (28 if stem == "construction" else 10)
    assert all(len(row.splitlines()) == 5 for row in rows)
    lines = " ".join(x.split("|")[1] for row in rows for x in row.splitlines()[1:])
    text = (d / (md + ".md")).read_text().split("---")[0]
    body = " ".join(
        l for l in text[text.index("## 00:00") :].splitlines() if not l.startswith("##")
    )
    assert words(lines) == words(body), stem
    headings = re.findall(r"^## (\d+):(\d+)  ·  (.*)$", text, re.M)
    assert [row.splitlines()[0].split(" :: ")[1] for row in rows] == [
        h[2] for h in headings
    ]
    html = (d / (score + ".html")).read_text()
    times = re.findall(r'data-t="([\d.]+)" data-stop="([\d.]+)"', html)
    assert len(times) == len(re.split(r"(?<=[.?!]) ", lines))
    end = 0
    for a, b in times:
        assert end <= float(a) < float(b)
        end = float(b)
    if media:
        assert end < float(info["streams"][0]["duration"])
        for chapter, row, (minutes, seconds, _) in zip(
            info["chapters"], rows, headings, strict=True
        ):
            assert int(float(chapter["start_time"])) == 60 * int(minutes) + int(seconds)
            assert chapter["tags"]["title"] == row.splitlines()[0].split(" :: ")[1]
    subs = (d / (srt + ".srt")).read_text()
    assert (d / (track + ".vtt")).read_text() == "WEBVTT\n\n" + re.sub(
        r"(?<=\d\d:\d\d:\d\d),(?=\d\d\d)", ".", subs
    )
    assert words(
        " ".join(" ".join(s.splitlines()[2:]) for s in subs.strip().split("\n\n"))
    ) == words(lines)
    print(
        stem,
        len(rows),
        "titles,",
        len(times),
        "sentences. Scripts, transcripts, SRT and VTT agree.",
    )

    if media:
        assert [x["codec_name"] for x in info["streams"][:3]] == [
            "h264",
            "aac",
            "mov_text",
        ]
        assert (
            abs(
                float(info["streams"][1]["duration"])
                - float(info["streams"][0]["duration"])
            )
            < 0.01
        )
        assert (info["streams"][0]["width"], info["streams"][0]["height"]) == (
            1920,
            1080,
        )
        print(stem, "media and chapter times checked")


def main():
    if not __debug__:
        raise RuntimeError("This check requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--media", type=Path, help="path to a built site")
    media = parser.parse_args().media
    base = Path(__file__).resolve().parents[1]
    check_graph(base / "python", base / "python/one-edge.json", base)
    check_tables(base)
    check_lean(base / "lean")
    folder = media / "film" if media else None
    if media:
        import hashlib

        for line in (base / "film/SHA256SUMS").read_text().splitlines():
            digest, name = line.split()
            hasher = hashlib.sha256()
            with (folder / name).open("rb") as stream:
                for block in iter(lambda: stream.read(1 << 20), b""):
                    hasher.update(block)
            assert digest == hasher.hexdigest(), name
        print("Both films and the zoom clip match the source manifest.")
    check_film(
        base / "film",
        "construction",
        "proof",
        "Speech",
        "Transcript",
        "Captions",
        "story",
        12,
        folder,
    )
    check_film(
        base / "film",
        "worked-example",
        "example",
        "Worked-example-speech",
        "Worked-example",
        "Worked-example",
        "example",
        24,
        folder,
    )


if __name__ == "__main__":
    main()
