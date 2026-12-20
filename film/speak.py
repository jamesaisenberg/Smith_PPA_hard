import os

os.environ.update(
    OMP_NUM_THREADS="2",
    OPENBLAS_NUM_THREADS="1",
    MKL_NUM_THREADS="1",
    NUMEXPR_NUM_THREADS="1",
)
import json
import sys
import time
import wave

import numpy as np
import onnxruntime as rt
from kokoro_onnx import Kokoro
from pronounce import check_pronunciation, performance
from script import D, scenes, phrases, plain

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
voice = "40% af_heart, 60% af_kore"
style = 0.4 * k.get_voice_style("af_heart") + 0.6 * k.get_voice_style("af_kore")


def narrate(text, fn):
    start = time.time()
    groups = list(phrases(text))
    sentences = [plain(" ".join(x)) for x in groups]
    sounds = [performance(g, k.tokenizer) for g in groups]
    cache = fn.with_suffix(".json")
    spec = dict(text=plain(text), score=text, phrases=sounds, voice=voice, treatment=2)
    if cache.exists() and fn.exists() and json.loads(cache.read_text())["spec"] == spec:
        return
    clips = []
    lengths = []
    for line, phrase in zip(sentences, sounds, strict=True):
        dense = any(
            x in line.split() for x in ("zero", "one", "PPA", "x", "y", "A", "T")
        )
        rate = 0.87 if dense else 0.92
        raw, sr = k.create(
            phrase, voice=style, speed=rate, lang="en-us", is_phonemes=True
        )
        assert sr == 24000
        idx = np.flatnonzero(np.abs(raw) > 0.003)
        trimmed = raw[max(0, idx[0] - 960) : idx[-1] + 1050]
        assert len(trimmed) > sr * 0.3
        # Separate statements, with an extra beat after a question.
        pause = int(sr * (0.74 if line.endswith("?") else 0.40 if dense else 0.32))
        clips.extend([trimmed, np.zeros(pause, dtype="f")])
        lengths.append([len(trimmed), pause])
    lengths[-1][1] = 0
    x = np.concatenate(clips[:-1])
    level = np.sqrt(np.mean(x * x))
    gain = min(0.11 / max(level, 0.002), 0.95 / max(0.001, np.max(np.abs(x))))
    with wave.open(str(fn), "w") as f:
        f.setparams((1, 2, sr, 0, "NONE", ""))
        f.writeframes((x * gain * 32767).astype("<i2").tobytes())
    cache.write_text(
        json.dumps(dict(spec=spec, lengths=lengths), ensure_ascii=False, indent=2)
    )
    print(fn, round(len(x) / sr, 3), round(time.time() - start, 2), flush=True)


if __name__ == "__main__":
    check_pronunciation(k.tokenizer)
    for i, scene in enumerate(scenes, 1):
        if len(sys.argv) > 1 and str(i) not in sys.argv[1:]:
            continue
        header, *cues = scene
        assert len(cues) == 4, (i, header)
        for j, raw in enumerate(cues):
            narrate(raw.strip().split("|")[-1], D / "audio" / ("%02d%d.wav" % (i, j)))
