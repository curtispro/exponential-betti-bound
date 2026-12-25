#!/usr/bin/env bash
# Run from any working directory after fetching the pinned mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
lake env lean --version
lake build Betti
report="$(lake env lean Audit.lean)"
printf '%s\n' "$report"
for name in theoremA exponential_b2 smooth_b2
do
  if ! grep -Fq "'Betti.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$report"
  then
    echo "Unexpected dependencies for Betti.$name" >&2
    exit 1
  fi
done
lake env lean --run Replay.lean
