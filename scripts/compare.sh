#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

python3 -B - <<'PY'
import json
from pathlib import Path

cfg = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
assert "external_kernels" not in cfg, "comparator.json must not contain external_kernels"
PY

if [[ -n "${CON_RON:-}" ]]; then
  tmpcfg=$(mktemp)
  trap 'rm -f "$tmpcfg"' EXIT
  python3 -B - "$CON_RON" "$tmpcfg" <<'PY'
import json, sys
from pathlib import Path

con_ron, out = sys.argv[1], Path(sys.argv[2])
cfg = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
cfg["external_kernels"] = [
    {"name": "con-ron", "cmd": [con_ron, "--jobs=2", "--verified"]}
]
out.write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")
PY
  lake comparator --config "$tmpcfg"
else
  lake comparator --config comparator.json
fi
