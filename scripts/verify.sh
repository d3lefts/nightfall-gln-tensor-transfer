#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
toolchain="$(cat lean-toolchain)"
[[ "$(lean --version)" == *"4.36.0"* ]] || { echo "Expected $toolchain"; exit 1; }
lean --version
lake --version
lake exe cache get
lake build
for module in AsymmetricContraction AsymmetricChain AsymmetricParameters SharpCos SharpBohr FullTransfer GLNMatrixAdapter BoundedExpansion ArithmeticRecovery ArithmeticTensor SplitArithmetic Solution; do
  lake env leanchecker --verbose "$module"
  printf "KERNEL REPLAY %s EXIT 0\n" "$module"
done
# Preserve actual universe parameter names and compare every definition body.
audit_tmp=$(mktemp -d)
trap 'rm -rf "$audit_tmp"' EXIT
for module in Challenge Solution; do
  cp "scripts/audit/Exact$module.lean.txt" "$audit_tmp/Exact$module.lean"
  lake env lean "$audit_tmp/Exact$module.lean" > "$audit_tmp/$module.txt"
  test "$(grep -Ec '^(TYPE|VALUE) ' "$audit_tmp/$module.txt")" = 33
done
cmp "$audit_tmp/Challenge.txt" "$audit_tmp/Solution.txt"
printf "EXACT STATEMENT AND CONCRETE DEFINITION AUDIT: 33 MATCHING RECORDS (universe names preserved)\n"
sha256sum "$audit_tmp"/Challenge.txt "$audit_tmp"/Solution.txt
./scripts/verify-comparator.sh
