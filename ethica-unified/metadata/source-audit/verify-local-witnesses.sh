#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
audit="$PWD/metadata/source-audit"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lake build $(sed -n 's/^import \(Ethica.*\)/\1/p' "$audit/CheckLocalWitnesses.lean" "$audit"/local-witnesses/*.lean |sort -u) >"$audit/local-witness-build.log" 2>&1
export LEAN_PATH="$tmp"
for f in BridgeRemovalIIIIVV BridgeRemovalII0708 BridgeRemovalII04 BridgeRemovalII091113 BridgeRemovalIII07 LocalII08 LocalIIIIV LocalIVV LocalLaterInference LocalPartIExtra LocalII49 LocalIII03Origin LocalII43Scope LocalII32Truth LocalIV07Comparison LocalII37 LocalIII05 LocalIII11 LocalV04 LocalV02 LocalV03 LocalV05 LocalV06 LocalV07 LocalV08 LocalV09 LocalIII09 LocalIV27 LocalI01I31 LocalII11II12 LocalII13Scope LocalII14Scope LocalII15Scope LocalII16Scope LocalII17Scope LocalII18Scope LocalII19Scope LocalII20Scope LocalII21Scope LocalII22Scope LocalII23Scope LocalII24Scope LocalII25Scope LocalII26Scope LocalII27Scope LocalII28Scope LocalII29Scope LocalII30Scope LocalII31Scope LocalII33II34Scope LocalII35Scope LocalII36Scope LocalII38II39Scope LocalII40Scope LocalII01II02II03II06Scope LocalII41II42Scope LocalII44ToII46Scope LocalII47II48Scope LocalIII01III04III10Scope LocalIII02Scope LocalIII12ToIII15Scope LocalIII16ToIII21Scope LocalIII22ToIII27Scope LocalIII28ToIII35Scope LocalIII36ToIII42Scope LocalIII43ToIII49Scope LocalIII50ToIII59Scope LocalIV01ToIV05Scope LocalIV06ToIV12Scope LocalIV13ToIV20Scope LocalIV21ToIV26Scope LocalIV28ToIV36Scope LocalIV37ToIV44Scope LocalIV45ToIV53Scope LocalIV54ToIV61Scope LocalIV62ToIV73Scope LocalV01ToV20RemainingScope LocalV21ToV32Scope LocalV34ToV42Scope; do
  lake env lean -o "$tmp/$f.olean" "$audit/local-witnesses/$f.lean"
done >"$audit/local-witness-files.log" 2>&1
lake env lean "$audit/CheckLocalWitnesses.lean" >"$audit/local-witness-axioms.log"
python3 - "$audit/local-witness-axioms.log" <<'PYVERIFY'
from pathlib import Path
import re,sys
s=re.sub(r'\n +',' ',Path(sys.argv[1]).read_text())
lines=re.findall(r"^'[^']+' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
expected = sum(line.split('\t')[2]=='局所不足を確認'
               for line in Path(sys.argv[1]).with_name('original-local-verdicts.tsv').read_text().splitlines()[1:])
assert len(lines)==expected,(len(lines),expected,s)
assert all(set(y.strip() for y in x.split(','))<={'','propext','Classical.choice','Quot.sound'} for x in lines),s
print(f'{expected} local witnesses replayed')
PYVERIFY
