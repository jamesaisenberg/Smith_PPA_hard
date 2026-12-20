#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake build SmithOdd
lake env lean -DautoImplicit=false Example.lean
lake env lean -DautoImplicit=false Audit.lean
lake env leanchecker --verbose SmithOdd
