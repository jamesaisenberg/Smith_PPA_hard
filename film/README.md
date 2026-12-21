# Films for the four-input proof

Chapter 3 follows the pivot pairing used in the [membership proof](../lean/Membership.lean). Chapter 28 explains what [Lean checks](../guide/smith-statement.pdf) and ends with the cubic case.

The [full explanation](https://jamesaisenberg.github.io/Smith_PPA_hard/film/SMITH-construction.mp4) starts from the problem, the theorem and the parity argument. The reduction overview is chapter 5. The [worked example](https://jamesaisenberg.github.io/Smith_PPA_hard/film/SMITH-worked-example.mp4) can be watched separately. Both MP4s contain audio, chapter markers and optional English subtitles. The adjacent .srt and .vtt files support players that do not display embedded subtitles.

Opus 5.5 prepared the first drafts of the [explainer script](story.txt) and [example script](example.txt). Both scripts have since been revised to match the full proof and timed for the diagrams. The first line of each scene gives the scene type and title. Each of the next four lines pairs the diagram caption with its narration. Read [the explainer transcript](Transcript.md) and [the example transcript](Worked-example.md) or open the sentence players [here](https://jamesaisenberg.github.io/Smith_PPA_hard/film/Speech.html) and [here](https://jamesaisenberg.github.io/Smith_PPA_hard/film/Worked-example-speech.html) for timing and phonemes. The synthetic voice uses Kokoro, 40 percent af_heart and 60 percent af_kore.

## Narration

The voice receives phonemes for letter names, PPA, technical terms and words such as “copies”. The narrator slows for dense counts and sequences of symbols. Asterisks mark emphasis. A spaced tilde adds a breath, a spaced slash groups words, and a caret before punctuation extends the pause between sentences. The players show the phonemes, intended emphasis and recorded timing for each sentence. Subtitles omit the editing marks.

## Following one ring

At 06:14 of the worked example, watch the gold arc on the left. The opening view uses the entire exported graph at reduced scale. It fades out before magnification. The camera follows the same 114 vertex identifiers in a new vector drawing at each frame, with fewer surrounding wires at low magnification. The ring opens into a circle. Its link goes to marker 84. For a closer look, open [the same ring](https://jamesaisenberg.github.io/Smith_PPA_hard/explorer/#y) or choose **Full graph** and **Find the y ring**. Each vertex has the same number in the film, explorer and edge list.

The example runs at 24 frames per second and the proof at 12. Both are 1920 by 1080. The MP4s have fixed resolution. The graph in the explorer redraws when you zoom.

## Rebuild

Use Python with Pycairo for drawing, DejaVu Sans, FFmpeg with libx264 and ffprobe. For speech use a separate Python environment with kokoro-onnx 0.6.1, onnxruntime 1.32.0 and numpy 2.5.5. Provide the [Kokoro ONNX](https://github.com/thewh1teagle/kokoro-onnx) weights kokoro-v1.0.int8.onnx and voices-v1.0.bin outside this package. The films, captions and reading scores work without the models.

From this directory, with SMITH_MODELS set to the absolute model directory and VOICE_PYTHON set to its environment's Python executable, run the following.

    bash build.sh example
    bash build.sh main
    python3 extras.py

The build streams frames to FFmpeg in chapters. For previews set SMITH_FILM and SMITH_BUILD to the same values used for a build and run python3 render.py --preview. The checked graph export in ../explorer/graph.js is required. Diagrams with a small number of positions illustrate the local rules. The dense overview uses the full edge list and the worked ring views use phase information from the actual cycles.

The [25.75-second zoom excerpt](https://jamesaisenberg.github.io/Smith_PPA_hard/film/smith-ring-zoom.mp4) starts in chapter 7 of the worked example. The [release manifest](SHA256SUMS) identifies the rendered MP4 files. See the [site build](../pages/README.md) for distribution and playback checks.
