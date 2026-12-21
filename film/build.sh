#!/bin/bash
# First argument main or example. Provide a local Kokoro installation and the model folder.
set -euo pipefail
export SMITH_FILM="${1:-example}"
case "$SMITH_FILM" in main|example) ;; *) exit 2;; esac
cd "$(dirname "$0")"
: "${SMITH_MODELS:?Set SMITH_MODELS to the absolute path containing the two Kokoro files}"
: "${VOICE_PYTHON:?Set VOICE_PYTHON to the Python executable with kokoro-onnx}"
export SMITH_BUILD="${SMITH_BUILD:-$PWD/build-$SMITH_FILM}"
mkdir -p "$SMITH_BUILD"
if [ ! -e "$SMITH_BUILD/models" ]; then
 ln -s "$SMITH_MODELS" "$SMITH_BUILD/models"
fi
"$VOICE_PYTHON" -B speak.py
python3 -B timing.py
python3 -B render.py
python3 -B finish.py
