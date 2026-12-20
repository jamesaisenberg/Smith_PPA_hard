"""Check shared facts and detect stale generated files. No network or dependencies."""

import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run agreement.py with assertions enabled")

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "explorer"))
from build import document


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def lean_checks():
    source = ROOT / "lean"
    modules = {
        p.relative_to(source).with_suffix("").as_posix().replace("/", ".")
        for p in (source / "SmithOdd").glob("*.lean")
    } | {"SmithOdd"}
    seen = set()
    stack = ["SmithOdd"]
    while stack:
        name = stack.pop()
        if name not in seen:
            seen.add(name)
            data = read("lean/" + name.replace(".", "/") + ".lean")
            assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b", data), name
            stack += re.findall(r"^(?:public )?import (SmithOdd\.\w+)", data, re.M)
    assert (
        modules
        == seen
        == set(re.findall(r"^replaying (\S+)", read("checks/kernel.txt"), re.M))
    )
    results = read("checks/lean.txt")
    for name in [
        "TwoHubs.all_instances_and_all_tours",
        "TwoHubs.list_ppaHard",
        "TwoHubs.ppaHard",
        "SMITH_odd_ppaHard",
        "SMITH_odd_list_ppaHard",
        "CubeFormula.colored_cube_correspondence",
    ]:
        assert (
            f"'SmithOdd.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            in results
        )
    print(
        f"Lean import and recorded kernel lists match ({len(seen)} modules). Six recorded axiom lists match."
    )


def numbers(d):
    paper = read("paper/smith.tex")
    g = d["graph"]
    assert d["left"] + d["right"] == d["width"] == g["storage_children"] == 323
    assert d["events"] == d["width"] + 1
    assert (
        g["ordinary_edges"] == 2 * g["marked_edges"]
        and g["ordinary_vertices"] == 2 * g["marked_vertices"]
    )
    assert (
        2 * g["ordinary_edges"]
        == 3 * (g["ordinary_vertices"] - 2) + 2 * g["hub_degree"]
    )
    assert d["public"] == 2 * 42070 + 1
    assert sorted(d["coords"]) == list(range(1, 324)) and d["coords"][-1] == 122
    assert g["chorded_child_vertices"] == [58 + 24 * 11577]
    for x in [
        g[key]
        for key in (
            "marked_vertices",
            "ordinary_vertices",
            "marked_edges",
            "ordinary_edges",
            "root_commands",
            "hub_degree",
        )
    ] + [d["public"], *g["chorded_child_vertices"]]:
        assert f"{x:,}".replace(",", r"\,") in paper, x
    for row in d["nodes"]:
        assert '("{}", "{}")'.format(row["name"], row["record"]) in read(
            "lean/Example.lean"
        )
    for i, t in enumerate(d["tapes"]):
        assert t.startswith("0" + str(i) * 2 + "000" + "0" * 5)
        assert t[120:] == "1" + "0" * 202
    for table in ("bd", "cell"):
        assert " ".join(f"({a},{b})" for a, b in d[table]) in " ".join(paper.split()), (
            table
        )
    for case in d["ring"]["results"]:
        for key in ("counts", "gaps"):
            assert ",".join(map(str, case[key])) in paper
    assert sum(c["omit"] for c in d["cases"]) == 3
    assert len(d["cases"]) == 30 and min(min(c["loops"]) for c in d["cases"]) > 1
    report = read("checks/full.txt")
    assert json.JSONDecoder().raw_decode(report)[0] == g
    for name in ["0", "1", *d["pairs"]]:
        variant = "ordinary" if len(name) == 2 else "marked"
        assert f"Checked {variant} {name} decoded {list(name)}" in report
    assert "Degree checks passed" in report
    print(
        "Shared records, 34 base wires, 15 cell wires, gap counts, tapes and all six recorded tour checks agree."
    )


def media(d):
    html = read("explorer/index.html")
    assert html == document(), "Rebuild the explorer"
    assert (
        json.loads(html.split('type="application/json">')[1].split("</script>")[0]) == d
    )
    story = read("film/story.txt").strip().split("\n\n")
    narration = read("film/Transcript.md")
    subtitles = read("film/Captions.srt")
    assert len(story) == 25
    texts = []
    for chapter in story:
        title, *cues = chapter.splitlines()
        assert len(cues) == 4 and "·  " + title in narration
        for cue in cues:
            line = cue.split("|")[-1]
            assert line in narration
            texts.append(line)
    captions = [block.splitlines()[2:] for block in subtitles.strip().split("\n\n")]
    assert (
        " ".join(" ".join(lines) for lines in captions).split()
        == " ".join(texts).split()
    )
    assert "example.json" in read("film/draw.py")
    print(
        f"Offline bundle matches. All {len(texts)} scripted cues match the transcript and {len(captions)} captions."
    )
    mp4 = ROOT / "film" / "SMITH-construction.mp4"
    if mp4.exists():
        h = hashlib.sha256()
        with mp4.open("rb") as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                h.update(block)
        print(
            "MP4 matches recorded render."
            if h.hexdigest() in read("checks/film.txt")
            else "Local MP4 differs from the recorded render."
        )
        info = json.loads(
            subprocess.check_output(
                [
                    "ffprobe",
                    "-v",
                    "error",
                    "-show_streams",
                    "-show_chapters",
                    "-show_format",
                    "-of",
                    "json",
                    str(mp4),
                ]
            )
        )
        assert float(info["format"]["duration"]) == 1200
        assert [a["codec_name"] for a in info["streams"][:3]] == [
            "h264",
            "aac",
            "mov_text",
        ]
        assert int(info["streams"][0]["nb_frames"]) == 18000
        assert [a["tags"]["title"] for a in info["chapters"]] == [
            c.splitlines()[0] for c in story
        ]
        print("Local MP4 duration, streams, frame count and chapters agree.")
    else:
        print("Rendered MP4 is absent. Checked film sources only.")


def links():
    for folder in (".", "lean", "python", "checks", "film", "paper", "explorer"):
        for path in (ROOT / folder).glob("*.md"):
            for target in re.findall(r"\]\(([^)]+)\)", path.read_text()):
                if "://" not in target:
                    assert (path.parent / target.split("#")[0]).exists(), (path, target)
    print("Local Markdown links resolve.")


if __name__ == "__main__":
    data = json.loads(read("checks/example.json"))
    lean_checks()
    numbers(data)
    media(data)
    links()
