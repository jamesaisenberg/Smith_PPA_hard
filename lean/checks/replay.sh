#!/usr/bin/env bash
# Run after lake build. Each module is kernel-replayed against its imports.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
if [[ ${1:-} == --all ]]; then
  mapfile -t modules < <(sed -e 's/\.lean$//' order)
  lake env leanchecker --verbose SmithOdd "${modules[@]}"
else
  lake env leanchecker --verbose Completeness StrictHubs PlainTour Membership RotationCost PathLeaf PathCode PivotCount Rotation \
    RawStatement MainTheorem ListVersion PairedTours ShortComplete \
    Openings FullPassive DirectMaps EdgeCount ArbitraryDegree Interface
fi
