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
./scripts/verify-comparator.sh
