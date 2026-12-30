#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
toolchain="$(cat lean-toolchain)"
[[ "$(lean --version)" == *"4.36.0"* ]] || { echo "Expected $toolchain"; exit 1; }
lake exe cache get
lake build
lake env leanchecker --verbose AsymmetricContraction AsymmetricChain AsymmetricParameters SharpCos SharpBohr FullTransfer GLNMatrixAdapter BoundedExpansion Solution
./scripts/verify-comparator.sh
