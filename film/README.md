# How a second tour reveals a leaf

The film has 25 chapters, 100 narrated cues and 18,000 frames at 15 frames per second. Its running time is 20 minutes. See the [chapter transcript](Transcript.md), [English captions](Captions.srt) and [script](story.txt). The MP4 is a local build product. All diagrams are drawn by [draw.py](draw.py) from the script and the [shared construction data](../checks/example.json).

## Render from source

Run these commands in this directory. Use a Python environment with `kokoro-onnx` for narration. The tested environment used Python 3.12, kokoro-onnx 0.6.1, ONNX Runtime 1.32.0 and NumPy 2.5.5. The graphics environment used Python 3.14, Pycairo 1.27, Pillow 12.1, Lato, DejaVu Sans Mono, and FFmpeg 8 with ffprobe, libx264 and AAC. Both environments can share the same build directory.

1. Put the two files from the [Kokoro ONNX model release](https://github.com/thewh1teagle/kokoro-onnx/releases/tag/model-files-v1.0) in `build/models/`. The models and voice data are external dependencies. The narration uses the synthetic voice `af_heart`.
2. Run `python3 speak.py` in the narration environment. Audio clips are cached by text. Start with a fresh build directory if changing the voice or speech engine.
3. Use the graphics environment for the remaining steps.

```sh
python3 timing.py
python3 render.py check 1 5
python3 render.py render 1 25
python3 finish.py
```

The preview command is optional. The last command checks chapter lengths, muxes the captions and audio, and decodes the entire result before installing `SMITH-construction.mp4` here. Set `SMITH_BUILD` to use a different working directory containing the `models` subdirectory. Timing changes can require rendering every chapter again. Different versions of the voice model, fonts and encoder can change the exact audio or pixel output.

The model files used for the recorded render had these SHA-256 digests.

```text
6e742170d309016e5891a994e1ce1559c702a2ccd0075e67ef7157974f6406cb  kokoro-v1.0.int8.onnx
bca610b8308e8d99f32e6fe4197e7ec01679264efed0cac9140fe9c29f1fbf7d  voices-v1.0.bin
```
