#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -x "$HOME/.elan/bin/lake" ]]; then export PATH="$HOME/.elan/bin:$PATH"; fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
sha256sum -c inputs.sha256
sha256sum -c fourcolor.sha256
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/GroupTheory/Perm/Cycle/Type.olean || ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Combinatorics/SimpleGraph/DegreeSum.olean ]]; then
  # Fetch only the Mathlib import closure used by this project.
  modules=$(cat mathlib-modules.txt)
  lake exe cache get $modules
fi
lake build Go13
