#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
lake build
lake env lean -j1 -DautoImplicit=false checks/Check.lean
python3 -B checks/statement.py
bash checks/replay.sh "$@"
