"""Check manuscript counts and unique Lean witnesses against 259 main rows."""
from collections import Counter
from pathlib import Path
import csv,re
a=Path('metadata/source-audit')
def rows(p):
    with (a/p).open() as f: return list(csv.reader(f,dialect='excel-tab'))[1:]
ns=dict(zip('I II III IV V'.split(),(36,49,59,73,42)))
ledger=rows('original-local-verdicts.tsv')
assert len(ledger)==259 and {r[0] for r in ledger}=={f'{p}.{n}' for p,c in ns.items() for n in range(1,c+1)}
tags={'局所不足を確認':'局所的不足を反例台帳に登録','条件明記の上で局所導出':'条件を明記して局所導出','候補: 一部機械検証':'一部の検査を通過','保留：引用公理の異読':'引用公理の異読で保留','個別判定保留':'個別判定を保留'}
assert all(r[2] in tags for r in ledger)
cnt=Counter((r[0].split('.')[0],r[2]) for r in ledger)
doc=Path('publication/article.tex').read_text()
for k,label in tags.items():
    v=[cnt[p,k] for p in ns]
    line=label+' & '+' & '.join(map(str,v+[sum(v)]))
    assert any(l.rstrip('\\')==line for l in doc.splitlines()),line
    print(line)
gaps={r[0] for r in ledger if r[2]=='局所不足を確認'}
w=rows('local-witness-map.tsv')
q=re.findall(r'^#print axioms (\S+)',(a/'CheckLocalWitnesses.lean').read_text(),re.M)
assert len(w)==len(q)==len(set(q))==len(gaps)
assert gaps=={r[0] for r in w}
assert set(q)=={r[1] for r in w}
print(f'{len(gaps)} unique local Lean declarations; 259 text rows accounted for.')
