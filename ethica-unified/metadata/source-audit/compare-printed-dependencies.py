#!/usr/bin/env python3
"""Conservative name-based crosswalk for the Latin-checked citation rows.

No match means only that the registered declaration name was not found
in the proof-body graph. Definitions may be unfolded or renamed,
and 'the preceding proof' can be a methodological direction.
"""
import csv
from pathlib import Path
import re
from collections import defaultdict, deque, Counter

p = Path(__file__).resolve().parent

def read(path):
    with path.open(encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))

main = {r['命題']:r['現行Lean宣言'].split(' / ') for r in read(p/'whole-main-current.tsv')}
rg = re.compile(r'(IV|III|II|I|V)0*([1-9]\d?)(c[1-9]?|s[1-9]?)?$')
unit_roots = defaultdict(list)
for u in read(p/'printed-unit-roots.tsv'):
    unit_roots[(u['命題'],u['証明区分'])].append(u['lean_declaration'])
checked_roots = {r['lean_declaration'] for r in read(p/'evidence/audited-declaration-roots.tsv')}
implicit_ids = {
    'I.13c': 'I.13', 'I.14c1': 'I.14', 'I.14c2': 'I.14',
    'I.16c1': 'I.16', 'I.16c2': 'I.16', 'I.16c3': 'I.16',
    'I.17c1': 'I.17', 'I.20c1': 'I.20', 'I.20c2': 'I.20',
    'I.24c': 'I.24', 'I.32c1': 'I.32', 'I.32c2': 'I.32',
    'II.11c': 'II.11', 'II.13c': 'II.13', 'II.16c1': 'II.16',
    'II.16c2': 'II.16', 'II.39c': 'II.39', 'II.44c1': 'II.44',
    'IV.56c': 'IV.56', 'IV.64c': 'IV.64', 'IV.69c': 'IV.69',
    'V.3c': 'V.3', 'V.18c': 'V.18', 'V.34c': 'V.34', 'V.36c': 'V.36',
}
method = {
    'I.22': {'I.21'}, 'II.2': {'II.1'}, 'II.22': {'II.20'},
    'II.27': {'II.25'}, 'II.31': {'II.30'},
    'III.24': {'III.22'}, 'III.26': {'III.25','III.21'},
    'III.27c1': {'III.22','III.21'}, 'III.41': {'III.40','III.40s'},
    'III.44': {'III.38'}, 'III.50': {'III.15'}, 'III.55c': {'III.53c'},
    'IV.17': {'IV.16'}, 'IV.54': {'IV.53'}, 'IV.66c': {'IV.65','IV.65c'},
}
locator = {'II.16c2': {'I.Appendix'}, 'III.51': {'II.PhysA1AfterL3'}}
roles = {
    ('II.12','II.9c'): '観念の対象に生じること',
    ('II.33','II.32'): '現行再構成では対象との一致のみ。真理への移行は不要', 
    ('III.3','II.38c'): '十全な観念があること',
    ('III.3','II.29c'): '不十分な観念があること',
    ('I.12','I.6'): '自己原因の箇所と、産出の矛盾の箇所の両方',
}
children = defaultdict(set)
aliases = defaultdict(set)
for r in read(p/'evidence/declaration-direct-edges.tsv'):
    if r['position']!='body':
        continue
    a,b=r['declaration'],r['direct_reference']
    children[a].add(b)
    for name in (a,b):
        m=rg.fullmatch(name.rsplit('.',1)[-1])
        if m:
            part,n,extra=m.groups()
            aliases[f'{part}.{int(n)}{extra or ""}'].add(name)
for source,decls in main.items():
    for decl in decls:
        if rg.fullmatch(decl.rsplit('.',1)[-1]):
            aliases[source].add(decl)

scoped = {
    'IV.22c': {'EthicaClosed.ThroughIVVirtue.IV22cForVirtue',
               'EthicaClosed.ThroughIVVirtue.IV22cFirstInConception'},
    'III.23': {'EthicaClosed.ThroughIIIEmbodied.III23Direction'},
    'II.12': {'EthicaClosed.ThroughIIConstitution.II12ForPrimary'},
    'I.6c': {'EthicaPartI.Extended.I06cMainRepaired'},
    'I.32c2': {'EthicaPartI.Extended.I32c2FullComparison'},
    'II.32': {'EthicaPartII.Extended.II32Agreement'},
    'IV.26': {'EthicaClosed.ThroughIVAgency.IV26RationalEffort'},
}
for source,decls in scoped.items():
    aliases[source].update(decls)
# Part I's fields and wrappers have the same declared Core law. D2Cross
# captures the cross-kind clause, not the illustrative body/thought examples.
for cap,numbers in [('A',range(1,8)),('D',(1,2,3,5))]:
    for n in numbers:
        label=f'{cap}{n}'
        law=label+'Cross' if label=='D2' else label
        key=f'I.{label}'
        alternatives={f'EthicaPartI.Core.{law}',f'EthicaPartI.CoreLaws.{law[0].lower()+law[1:]}',
            f'EthicaPartI.{law}'+('KindText' if label=='D2' else 'Text')}
        aliases[key].update(alternatives)
        if label=='D2':
            scoped[key]=alternatives

# Reversed matching is a candidate list only: a same-number declaration
# can have a narrower statement, and an unnumbered original reference can
# account for a Lean dependency that this table lists.
by_name = defaultdict(set)
for pid, decls in aliases.items():
    for name in decls:
        by_name[name].add(pid)
# An explicitly shared proof component is not a citation of the
# entire theorem. Check that BOTH registered proof bodies depend on
# the very same declaration before putting it in the crosswalk.
shared_component = {
    ('IV.49','III.25'): 'EthicaClosed.ThroughIIIEmbodied.affirmsFromPresentedJoy',
    ('III.26','III.25'): 'EthicaClosed.ThroughIIIEmbodied.effortFromPresentedPredication',
}
def path_to(roots, target):
    work=deque((n,[n]) for n in roots if n in checked_roots)
    seen=set()
    while work:
        node,path=work.popleft()
        if node in seen:
            continue
        seen.add(node)
        if node==target and len(path)>1:
            return path
        work.extend((child,path+[child]) for child in sorted(children.get(node,())))
    return []

rows=[]
extra_rows=[]
for r in read(p/'printed-citation-check.tsv'):
    key,kind=r['命題'],r['証明区分']
    targets=unit_roots.get((key,kind),main.get(key,[]) if kind=='主証明' else [])
    work=deque((n,[]) for n in targets if n in checked_roots)
    seen={}
    while work:
        node,path=work.popleft()
        if node in seen:
            continue
        this=path+[node]
        seen[node]=this
        for n in sorted(children.get(node,())):
            if n not in seen:
                work.append((n,this))
    ids=r['明示引用'].split() or ['明示引用なし']
    for root in targets:
        if root not in checked_roots:
            continue
        for dependency in sorted(children[root]):
            for pid in sorted(by_name.get(dependency, ())):
                if pid!=key and pid not in ids:
                    extra_rows.append((key,kind,r['CNR行'],root,pid,dependency))
    for cited in ids:
        hits=sorted((seen[n] for n in aliases.get(cited,()) if n in seen and len(seen[n])>=2),key=lambda v:(len(v),v))
        if not seen: status='現行グラフの照合起点なし'
        elif cited=='明示引用なし': status='原文に明示引用なし'
        elif not aliases.get(cited): status='宣言名への対応未登録'
        elif not hits: status='登録名の直接・間接参照なし'
        elif len(hits[0])==2: status='直接の宣言名参照'
        else: status='間接の宣言名参照'
        if hits and hits[0][-1] in scoped.get(cited,()):
            status+='（限定された照合経路）'
        if implicit_ids.get(key)==cited:
            source_kind='「ここから」等の帰結'
        elif cited in method.get(key,set()):
            source_kind='証明方法の指示'
        elif cited in locator.get(key,set()):
            source_kind='実例または定義の所在'
        elif cited=='明示引用なし':
            source_kind=cited
        else:
            source_kind='原文の番号・名称による指示'
        trace=' → '.join(hits[0]) if hits else ''
        component=shared_component.get((key,cited))
        if not trace and kind=='主証明' and component in seen and len(seen[component])>1:
            cited_path=path_to(main.get(cited,()),component)
            if cited_path:
                status='同じ部分証明を両方の命題が利用（引用命題全体の参照ではない）'
                trace=' → '.join(seen[component])+' ｜ '+' → '.join(cited_path)
        rows.append((key,kind,cited,status,trace,
                     r['CNR行'],source_kind,roles.get((key,cited),''),' / '.join(targets)))
with (p/'printed-dependency-crosswalk.tsv').open('w',encoding='utf-8',newline='') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(('命題','証明区分','原文の引用ID','Lean照合の種類','依存経路の例','CNR行','原文での参照の形','参照の役割（確認分）','Lean照合起点'))
    w.writerows(rows)
with (p/'printed-lean-extra-direct-candidates.tsv').open('w',encoding='utf-8',newline='') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(('命題','証明区分','CNR行','現行の証明宣言','原文参照欄にない番号（候補）','Leanの直接参照'))
    w.writerows(sorted(set(extra_rows)))
print(dict(Counter(r[3] for r in rows)))
print('追加の直接参照候補:',len(set(extra_rows)))
