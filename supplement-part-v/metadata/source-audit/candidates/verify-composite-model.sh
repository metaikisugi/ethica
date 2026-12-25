#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
base=metadata/source-audit/candidates
# Publish the canonical log only after a clean check. Concurrent
# retries must never truncate a still-running check's output.
tmp=$(mktemp "$base/.composite-model-axioms.XXXXXX")
src=$(mktemp "$base/CompositeJointXXXXXX.lean")
trap 'rm -f "$tmp" "$src"' EXIT
cat "$base/CompositeRecallInventory.lean" >"$src"
python3 "$base/joint-premise-inventory.py" emit >>"$src"
if ! lake env lean "$src" >"$tmp" 2>&1; then
  grep -A8 -E 'error:|warning:' "$tmp" >&2 || true
  exit 1
fi
python3 - "$tmp" <<'PY'
import re,sys
from pathlib import Path
p=Path(sys.argv[1])
s=p.read_text()
assert not re.search(r"error:|warning:|sorryAx", s)
records=re.findall(r"'[^']+' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
registered=Path("metadata/source-audit/candidates/CompositeRecallInventory.lean").read_text().count("#print axioms ")
assert len(records)==registered,(len(records),registered)
for ax in records:
    assert not {x.strip() for x in ax.split(",") if x.strip()}-{"propext","Classical.choice","Quot.sound"},ax
print(f"Checked {len(records)} declarations; expected axioms only.")
PY
python3 "$base/joint-premise-inventory.py" verify "$tmp"
python3 "$base/composite-model-index.py" "$tmp"
mv "$tmp" "$base/composite-model-axioms.log"
