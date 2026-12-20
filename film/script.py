"""The film scripts and the score used by the narrator."""

import os
import re
from pathlib import Path

F = Path(__file__).resolve().parent
atlas = os.environ.get("SMITH_FILM") == "atlas"
example = os.environ.get("SMITH_FILM") == "example"
D = Path(
    os.getenv(
        "SMITH_BUILD",
        F / ("build-atlas" if atlas else "build-example" if example else "build"),
    )
).resolve()
for sub in ["segments", "audio", "previews"]:
    (D / sub).mkdir(parents=True, exist_ok=True)
FPS = 24 if example else 15
title = (
    "From one edge to a second tour" if example else "How a second tour reveals a leaf"
)
stem = "SMITH-worked-example" if example else "SMITH-construction"
transcript = "Worked-example.md" if example else "Transcript.md"
captions = "Worked-example.srt" if example else "Captions.srt"
score = "Worked-example-speech.html" if example else "Speech.html"
source = "example.txt" if example else "story.txt"
if atlas:
    FPS = 20
    title = "Inside the full SMITH graph"
    stem = "SMITH-full-graph"
    source = "atlas.txt"
    transcript = "Full-graph.md"
    captions = "Full-graph.srt"
    score = "Full-graph-speech.html"
scenes = [i.splitlines() for i in (F / source).read_text().strip().split("\n\n")]
for scene in scenes:
    assert len(scene) == 5 and all(c.count("|") == 1 for c in scene[1:]), scene


def plain(line):
    return (
        re.sub(r" [/~] ", " ", line).replace("*", "").replace("[", "").replace("]", "")
    )


def phrases(line):
    """A slash groups words. A tilde adds a spoken breath at the boundary."""
    for sentence in re.split(r"(?<=[.!?]) ", line):
        assert sentence.endswith((".", "?", "!")) and sentence.count("*") % 2 == 0, (
            sentence
        )
        groups = re.split(r" ([/~]) ", sentence)
        assert all(g.count("[") == g.count("]") for g in groups), sentence
        yield groups
