#!/usr/bin/env python3
"""Record current main propositions without treating registered assumptions as proofs."""
import csv
import re
from collections import Counter
from pathlib import Path

repo=Path(__file__).resolve().parents[2]
audit=Path(__file__).resolve().parent

def rows(p):
    with p.open(encoding='utf-8',newline='') as f:
        return list(csv.DictReader(f,delimiter='\t'))

legacy=rows(repo.parent/'ethica-whole-audit'/'main-proposition-evidence.tsv')
by_id={r['主命題']:r for r in legacy}
limits=dict(I=36,II=49,III=59,IV=73,V=42)
targets=[f'{part}.{i}' for part,num in limits.items() for i in range(1,num+1)]
assert set(targets)==set(by_id) and len(legacy)==259
current_all=rows(repo/'publication'/'translation-current-map.tsv')
current=[r for r in current_all if re.fullmatch(r'[IV]+\.\d+',r['formula'])]
latest={r['formula']:r for r in current}
assert len(latest)==len(current)
assert set(latest)=={key for key in targets if not key.startswith('I.')}
core_tests=rows(repo.parent/'ethica-whole-audit'/'part1-core-countermodels.tsv')
local_tests=rows(audit/'original-local-verdicts.tsv')
local={r['命題']:r for r in local_tests}
core={}
for row in core_tests:
    core.setdefault(row['命題'],[]).append(row['宣言'])
assert len(local_tests)==len(local)
assert core.keys() <= by_id.keys() and local.keys() == by_id.keys()

def qualify(s):
    if s.startswith(('EthicaPart','EthicaClosed.')):
        return s
    return 'EthicaClosed.'+s

scope={}
for row in rows(audit/'checked-updates.tsv'):
    key=row['proposition']
    proof_name=row['lean_declaration'].split('.')[-1]
    if key in latest and proof_name in {item.split('.')[-1] for item in latest[key]['Lean'].split(' / ')}:
        scope.setdefault(key,[]).append(row['status'])
assert set(latest) <= scope.keys()
# Printed citations checked against CNR/ILIESI, proof lines 9299–9309,
# 9340–9344, 9370–9378 and 9406–9419. Scholia are distinct units.
printed_updates={
    'II.4':'I.30 I.14c1',
    'III.2':'II.6 II.D1 II.11',
    'V.39':'IV.38 IV.30 V.10 V.14 V.15 V.16 V.33',
    'V.40':'II.D6 III.3 III.3s',
    'V.41':'IV.22c IV.24',
    'V.42':'V.36 V.36s V.32c III.59 III.3 IV.D8 V.32 V.3c V.38',
}
printed_check=audit/'printed-citation-check.tsv'
if printed_check.is_file():
    for row in rows(printed_check):
        if row['証明区分']=='主証明':
            printed_updates[row['命題']]=row['明示引用']
index=[]
for key in targets:
    orig=by_id[key]
    other=latest.get(key)
    declarations=orig['Lean宣言'] if not other else other['Lean']
    if other:
        names=[]
        for decl in declarations.split(' / '):
            if '.' not in decl:
                assert names
                decl=names[-1].rsplit('.',1)[0]+'.'+decl
            names.append(qualify(decl))
    else:
        names=declarations.split(' / ')
    gap=local.get(key,{})
    index.append((key,orig['CNR行'],' / '.join(names),other['source'] if other else '',
                 printed_updates.get(key,orig['原文明示引用（収録分）']), ' ／ '.join(dict.fromkeys(scope[key])) if key in scope else orig['既存の照合判定'],
                 ' / '.join(core.get(key,[])),gap['原文局所判定'],gap['認める根拠'],gap['当該の不足'],gap['原文側Lean資料']))
fields=('命題','CNR行','現行Lean宣言','ソース','原文明示引用（収録分）','現行の照合判定と射程','第一部Coreの反例','原文局所判定','局所検査で認める根拠','局所検査の不足','局所検査の根拠宣言')
with (audit/'whole-main-current.tsv').open('w',encoding='utf-8',newline='') as f:
    csv.writer(f,delimiter='\t',lineterminator='\n').writerows([fields,*index])
# Use the same modules as the checked translation signatures, including
# scoped helpers not re-exported by the individual Part entry points.
entries=[repo/f'Ethica{part}.lean' for part in ('II','III','IV','V')]
entries.append(repo/'publication'/'CheckTranslation.lean')
script=['import Ethica',*sorted({line for entry in entries
    for line in entry.read_text().splitlines() if line.startswith('import ')})]
decls=list(dict.fromkeys(name for r in index for name in r[2].split(' / ')))
(audit/'CheckWholeMain.lean').write_text('\n'.join(script+[f'#print axioms {name}' for name in decls])+'\n')
status_names=('局所不足を確認','条件明記の上で局所導出','候補: 一部機械検証',
              '保留：引用公理の異読','個別判定保留')
by_part = {part:Counter(row['原文局所判定'] for key,row in local.items()
                        if key.startswith(part+'.')) for part in limits}
assert all(set(c) <= set(status_names) and sum(c.values()) == limits[part]
           for part,c in by_part.items())
with (audit/'local-status-by-part.tsv').open('w',encoding='utf-8',newline='') as f:
    out=csv.writer(f,delimiter='\t',lineterminator='\n')
    out.writerow(('部','主命題',*status_names))
    for part,c in by_part.items():
        out.writerow((part,limits[part],*(c[k] for k in status_names)))
    out.writerow(('総計',sum(limits.values()),*(sum(c[k] for c in by_part.values())
                                              for k in status_names)))
print('主命題対応:',dict(Counter(key.split('.')[0] for key,*_ in index)))
print('局所検査の反例登録:',dict(Counter(key.split('.')[0] for key,row in local.items() if row['原文局所判定']=='局所不足を確認')))
print('第一部Coreの反例登録:',len(core),'命題・',len(core_tests),'行')
print('主命題の検査宣言:',len(decls))
