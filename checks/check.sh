#!/usr/bin/env bash
# Source checkout checks. No Lean installation or MP4 files required.
set -euo pipefail
cd "$(dirname "$0")/.."
bash python/check.sh
python3 -B checks/verify.py
python3 -B checks/agreement.py
