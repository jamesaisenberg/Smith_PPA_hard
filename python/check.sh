#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for file in selector.py joint.py compact_graph.py check_compact.py check_shared.py check_cli.py obstruction.py; do
  python3 -B "$file"
done
