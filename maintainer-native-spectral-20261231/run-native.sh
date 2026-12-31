#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mode="${1:?baseline or patched}"
dest="${2:?fresh work directory}"
python prepare.py "$mode" "$dest"
cd "$dest"
lean --version | tee toolchain.log
grep -q 'version 4.34.1' toolchain.log
lake exe cache get
lake build +GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Vector:olean 2>&1 | tee build.log
lake env lean NativeAudit.lean > native-endpoints.log
if [[ "$mode" = patched ]]; then
  lake env lean NativeNewAudit.lean > new-endpoints.log
  lake env leanchecker Nightfall.SpectralStaircase
  lake env leanchecker Nightfall.NativeMetricConsumer
fi
for m in Defs Laws Vector; do
  lake env leanchecker "GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.$m"
done
