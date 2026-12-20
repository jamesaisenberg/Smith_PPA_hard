# Films about the SMITH reduction

| Film | Runtime | Chapters | Materials |
|---|---:|---:|---|
| How a second tour reveals a leaf | 29:40 | 29 | [Transcript](Transcript.md) · [Captions](Captions.srt) · [Sentence guide](Speech.html) · [Script](story.txt) |
| From one edge to a second tour | 7:23 | 9 | [Transcript](Worked-example.md) · [Captions](Worked-example.srt) · [Sentence guide](Worked-example-speech.html) · [Script](example.txt) |
| Inside the full SMITH graph | 5:09 | 5 | [Transcript](Full-graph.md) · [Captions](Full-graph.srt) · [Sentence guide](Full-graph-speech.html) · [Script](atlas.txt) |

The main film starts with a Hamiltonian cycle, parity and the problem of recovering a leaf from *any* answer. Chapters 4–8 explain the proof strategy before the details. Chapters 9–16 follow an input edge through the records and the changing predicate. Chapters 17–26 turn these changes into tours and rule out unintended solutions. Chapters 27–29 decode the answer, account for the size of the graph and return to cubic SMITH.

The worked example first uses an eight-vertex shortcut for the particular input whose two leaves we already know. At 03:05 it switches to the general reduction on the [same input](../python/one-edge.json). Run `python3 verify_example.py` to check all four small tours. Add `--full` to compile the general instance and check the [zoom coordinates](zoom.json).

The final film draws every edge in the large graph. At 02:05 it finds the public position. At 03:08 it zooms into storage ring 2 to read the answer. The [full graph guide](atlas/README.md) gives the scaling argument, exact counts and commands to reproduce the graph, tours, images and offline interactive viewer.

## Spoken mathematics

The [pronunciation rules](pronounce.py) distinguish letter names from articles, mark the stress of acronyms and supply pronunciations for words such as “copies”. The narrator uses Kokoro with 40% af_heart and 60% af_kore. We synthesize each sentence separately, slow down lines with mathematical labels and add pauses after questions. The caption file uses measured audio lengths. Breaks inside long sentences are estimates.

Each sentence guide opens locally in a browser. Keep the matching MP4 beside the HTML or choose it with the file picker. Click a timestamp to hear a single sentence or open its phonemes to see what the synthesizer received. The guides show editorial phrase groupings and emphasis. They do not attempt a full syntactic analysis or prescribe the exact pitch.

In the scripts, the left side of a vertical bar is the visual cue. The right side is spoken. A slash groups words, a tilde requests a breath, asterisks mark focus, and brackets show where a modifier attaches. [script.py](script.py) removes the marks for the transcript and subtitles. [speech_map.py](speech_map.py) displays them alongside the audio.

## Render from source

Run from this directory. Choose one row and export its SMITH_FILM value. Each film has a separate build directory. Use an absolute SMITH_BUILD to override that directory. Prepare the [graph data](atlas/README.md) before rendering the atlas, and use SMITH_DATA if the data are outside build-atlas/data.

| SMITH_FILM | Default build folder | Last chapter | Local MP4 |
|---|---|---:|---|
| main | build | 29 | SMITH-construction.mp4 |
| example | build-example | 9 | SMITH-worked-example.mp4 |
| atlas | build-atlas | 5 | SMITH-full-graph.mp4 |

The narration environment used Python 3.12, kokoro-onnx 0.6.1, ONNX Runtime 1.32.0 and NumPy 2.5.5. The graphics environment used Python 3.14, Pycairo 1.27, Pillow 12.1, Lato, DejaVu Sans Mono and FFmpeg 8 with ffprobe, libx264 and AAC. Put the two files from the [Kokoro ONNX release](https://github.com/thewh1teagle/kokoro-onnx/releases/tag/model-files-v1.0) in a models subdirectory of the selected build directory. The voice and model files are external dependencies.

~~~sh
export SMITH_FILM=main
last=29
# Narration environment
python3 speak.py
# Graphics environment, with the same exported variables
python3 timing.py
python3 render.py check 1 5
python3 render.py render 1 "$last"
python3 finish.py
~~~

The preview command is optional. The renderer draws the diagrams from the scripts and [shared data](../checks/example.json). The final command checks chapters, muxes the captions and audio and decodes the entire file before installing it here. Run [agreement.py](../checks/agreement.py) to compare scripts, transcripts, caption text, sentence counts, timing and chapter titles. See the [render record](../checks/film.txt) for frame counts and digests. Clean builds are advisable after engine or timing changes. Different versions of the voice model, fonts and encoder can change the exact output.

The model files used for the recorded render had these SHA-256 digests.

```text
6e742170d309016e5891a994e1ce1559c702a2ccd0075e67ef7157974f6406cb  kokoro-v1.0.int8.onnx
bca610b8308e8d99f32e6fe4197e7ec01679264efed0cac9140fe9c29f1fbf7d  voices-v1.0.bin
```
