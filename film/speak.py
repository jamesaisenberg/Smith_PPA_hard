import os

os.environ.update(
    OMP_NUM_THREADS="2",
    OPENBLAS_NUM_THREADS="1",
    MKL_NUM_THREADS="1",
    NUMEXPR_NUM_THREADS="1",
)
import re
import sys
import time
import wave

import numpy as np
import onnxruntime as rt
from kokoro_onnx import Kokoro
from timing import D, F

opt = rt.SessionOptions()
opt.intra_op_num_threads = 2
opt.inter_op_num_threads = 1
opt.enable_cpu_mem_arena = False
opt.add_session_config_entry("session.intra_op.allow_spinning", "0")
sess = rt.InferenceSession(
    str(D / "models/kokoro-v1.0.int8.onnx"),
    sess_options=opt,
    providers=["CPUExecutionProvider"],
)
k = Kokoro.from_session(sess, str(D / "models/voices-v1.0.bin"))
print("Voices", list(k.voices.keys())[:26], flush=True)
voice = "af_heart"


def say(text, fn):
    start = time.time()
    for a, b in [
        ("PPAD", "P P A D"),
        ("PPA", "P P A"),
        ("SMITH", "Smith"),
        ("XOR", "exclusive or"),
        ("AND", "and"),
        ("NOT", "not"),
        ("CNF", "C N F"),
        ("K₄", "the complete graph on four vertices"),
    ]:
        text = text.replace(a, b)
    parts = []
    sentences = re.split(r"(?<=[.!?]) ", text)
    for line in sentences:
        if parts and len(parts[-1]) + len(line) < 113:
            parts[-1] += " " + line
        else:
            parts.append(line)
    clips = []
    for line in parts:
        raw, sr = k.create(line, voice=voice, speed=1.0, lang="en-us")
        idx = np.flatnonzero(np.abs(raw) > 0.004)
        clips.append(raw[max(0, idx[0] - 1600) : idx[-1] + 3200])
        clips.append(np.zeros(2100, dtype="f"))
    x = np.concatenate(clips[:-1])
    x = np.asarray(x).reshape(-1)
    ix = np.flatnonzero(np.abs(x) > 0.004)
    x = x[max(0, ix[0] - 2000) : ix[-1] + 2700]
    level = np.sqrt(np.mean(x * x))
    gain = min(0.11 / max(level, 0.002), 0.95 / max(0.001, np.max(np.abs(x))))
    with wave.open(str(fn), "w") as f:
        f.setparams((1, 2, sr, 0, "NONE", ""))
        f.writeframes((x * gain * 32767).astype("<i2").tobytes())
    print(fn, round(len(x) / sr, 3), round(time.time() - start, 2), flush=True)


if __name__ == "__main__":
    if "sample" in sys.argv:
        say(
            "Imagine a graph with one Hamiltonian cycle already drawn. How hard is it to find a different one?",
            D / "demo.wav",
        )
    else:
        scenes = (F / "story.txt").read_text().strip().split("\n\n")
        for i, scene in enumerate(scenes):
            header, *cues = scene.splitlines()
            assert len(cues) == 4, (i, header)
            for j, raw in enumerate(cues):
                text = raw.strip().split("|")[-1]
                name = D / "audio" / ("%02d%d.wav" % (i + 1, j))
                check = name.with_suffix(".txt")
                if check.exists() and name.exists() and check.read_text() == text:
                    continue
                say(text, name)
                check.write_text(text)
