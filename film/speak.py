import os

os.environ.update(
    OMP_NUM_THREADS="2",
    OPENBLAS_NUM_THREADS="1",
    MKL_NUM_THREADS="1",
    NUMEXPR_NUM_THREADS="1",
)
import json
import re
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
    rates, rests = [], []
    for sentence, group in zip(sentences, groups, strict=True):
        # Multi-bit words, indices and counts need distinctly separated syllables.
        numeric = len(re.findall(r"\b(?:zero|one|two|three|four|five|six|seven|eight|nine|hundred|thousand)\b",sentence,re.I))
        symbols = len(re.findall(r"\b(?:PPA|SMITH|[A-Z]|[bcdfghijklmnpstuvwxyz])\b",sentence))
        strong = any("*" in chunk for chunk in group)
        rate = 0.88 if numeric >= 3 or symbols >= 3 else 0.91 if strong or numeric >= 2 or symbols >= 2 else 0.95
        rest = 0.83 if sentence.endswith("?") else 0.76 if any("^" in chunk for chunk in group) else 0.48 if numeric >= 2 or strong else 0.37
        rates.append(rate)
        rests.append(rest)
    spec = dict(text=plain(text), score=text, phrases=sounds, voice=voice, treatment=3, rates=rates, rests=rests)
    if cache.exists() and fn.exists() and json.loads(cache.read_text())["spec"] == spec:
        return
    clips = []
    lengths = []
    for line, phrase, rate, rest in zip(sentences, sounds, rates, rests, strict=True):
        raw, sr = k.create(
            phrase, voice=style, speed=rate, lang="en-us", is_phonemes=True
        )
        assert sr == 24000
        idx = np.flatnonzero(np.abs(raw) > 0.003)
        trimmed = raw[max(0, idx[0] - 1200) : idx[-1] + 1560]
        assert len(trimmed) > sr * 0.3
        # Separate statements, with an extra beat after a question.
        pause = int(sr * rest)
        # Short fades protect initial consonants and avoid clicks.
        trimmed[:144] *= np.linspace(0,1,144)
        trimmed[-240:] *= np.linspace(1,0,240)
        clips.extend([trimmed, np.zeros(pause, dtype="f")])
        lengths.append([len(trimmed), pause])
    lengths[-1][1] = 0
    x = np.concatenate(clips[:-1])
    level = np.sqrt(np.mean(np.concatenate(clips[::2]) ** 2))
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
