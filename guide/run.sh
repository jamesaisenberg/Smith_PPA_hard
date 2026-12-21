#!/bin/bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
project=${SMITH_PROJECT:-"$here/../lean"}
cd "$project"
export LEAN_NUM_THREADS=1
lake env lean -j1 "$here/FourVertices.lean"
lake env lean -j1 "$here/Dependencies.lean" > "$here/inventory.log"
grep '^{' "$here/inventory.log" > "$here/dependencies.jsonl"
