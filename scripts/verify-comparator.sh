#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for command in bwrap lake lean python3; do command -v "$command" >/dev/null; done
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do test -x "$prefix/bin/$tool"; done
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$prefix" <<'PY'
import json, sys
from pathlib import Path
c=json.loads(Path("comparator.json").read_text())
assert "external_kernels" not in c
c.pop("enable_nanoda",None)
c["external_kernels"]={"nanoda":[sys.argv[2]+"/bin/nanoda_bin"],"con-ron":[sys.argv[2]+"/bin/con-ron"]}
Path(sys.argv[1]).write_text(json.dumps(c))
PY
lake comparator --config "$config"
