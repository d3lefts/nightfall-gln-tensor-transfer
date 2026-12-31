#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# From a clean project: lake update; lake exe cache get. Or point at existing
# compiled pinned mathlib by exporting MATHLIB_PACKAGES=/path/to/.lake/packages.
packages="${MATHLIB_PACKAGES:-.lake/packages}"
export LEAN_PATH="$PWD:$(find "$packages" -type d -path '*/.lake/build/lib/lean' | paste -sd:)"
lean --version
while IFS= read -r mod; do
  echo "BUILD $mod"
  lean -o "$mod.olean" "$mod.lean"
done < BUILD_ORDER.txt
while IFS= read -r mod; do
  echo "KERNEL $mod"
  leanchecker "$mod"
done < NEW_MODULES.txt
python3 -I check_witness.py
python3 -I residual_dp.py
