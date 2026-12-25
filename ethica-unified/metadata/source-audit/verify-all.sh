#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
pdf=false
graph=false
for flag; do
  case "$flag" in
    --pdf) pdf=true;;
    --graph) graph=true;;
    *) printf 'Unknown option: %s\n' "$flag" >&2; exit 2;;
  esac
done
lean --version
# Build imported library modules used by standalone audit entry points.
# The root Ethica module does not import every audit dependency.
mapfile -t audit_targets < <(
  grep -rhE '^import Ethica([.]|$)' metadata/source-audit --include='*.lean' |
    sed 's/^import //' | sort -u
)
mapfile -t part_targets < <(sed -n 's/^import //p' EthicaII.lean EthicaIII.lean EthicaIV.lean EthicaV.lean | sort -u)
lake build Ethica "${part_targets[@]}" "${audit_targets[@]}"
for part in II III IV V; do lake env lean "Ethica$part.lean"; done
python3 publication/sync-translation.py
python3 metadata/source-audit/verify-whole-index.py
bash metadata/source-audit/candidates/verify-composite-model.sh
python3 metadata/source-audit/candidates/whole-model-gate.py
python3 metadata/source-audit/verify-citation-inventory.py
python3 metadata/source-audit/verify-ledger-publication.py
lake env lean metadata/source-audit/CheckWholeMain.lean > metadata/source-audit/whole-main-axioms.log
python3 - <<'PY'
from pathlib import Path
import re
audit=Path('metadata/source-audit')
expected=(audit/'CheckWholeMain.lean').read_text().count('#print axioms ')
report=(audit/'whole-main-axioms.log').read_text()
records=re.findall(r"'[^']+' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",report)
assert len(records)==expected, (len(records),expected)
assert all(not (set(s.strip() for s in item.split(',') if s.strip()) -
                {'propext','Quot.sound','Classical.choice'}) for item in records)
print(f'Main and associated declarations: {expected}; no project axioms or sorryAx')
PY
bash publication/build-paper.sh --audit-only
lake env lean metadata/source-audit/CheckII04ContentDependency.lean
bash metadata/source-audit/verify-local-witnesses.sh
lake env lean metadata/source-audit/local-witnesses/LocalV36cIdentityScope.lean > metadata/source-audit/v36c-local-axioms.log
grep -Fq "v36cDirectionAndSharedIdeaDoNotIdentifyRealizingActs' does not depend on any axioms" metadata/source-audit/v36c-local-axioms.log
# Associated proof only: not included in the 259-main witness count.
lake env lean metadata/source-audit/local-witnesses/LocalV34cScope.lean > metadata/source-audit/v34c-local-axioms.log
grep -Fq "'EthicaOriginalLocal.v34cTemporalPassivityDoesNotSupplyExhaustiveness' depends on axioms: [propext]" metadata/source-audit/v34c-local-axioms.log
if "$graph"; then
  python3 metadata/source-audit/inspect-proof-terms.py ../ethica-whole-audit/main-proposition-evidence.tsv metadata/source-audit/evidence
  python3 metadata/source-audit/citation-triage.py > metadata/source-audit/citation-triage.log
  python3 metadata/source-audit/compare-printed-dependencies.py > metadata/source-audit/printed-dependency-crosswalk.log
  python3 metadata/source-audit/verify-ii33-agreement-only.py
fi
if "$pdf"; then
  bash publication/build-translation.sh
  bash publication/build-paper.sh
  python3 publication/merge-current.py
fi
