#!/usr/bin/env python3
"""Candidates from Japanese proof translations, NOT verified Latin citations.

Keep actual direct Lean theorem locations separate from the translated
citation candidates and from the audited printed-source registry.
"""
from pathlib import Path
import csv
import re
from collections import Counter, defaultdict

p=Path(__file__).resolve().parent
repo=p.parents[1]
parts={'第一部':'I','第二部':'II','第三部':'III','第四部':'IV','第五部':'V'}
size=dict(I=36,II=49,III=59,IV=73,V=42)
heads=re.compile(r'\\(?:subsub|sub)?section\*\{([^{}]+)\}')
claim=re.compile(r'^命題\s*(\d+)$')
translated=re.compile(r'\\textbf\{証明の訳\}(?:\\quad)?(.*?)(?=\\par(?:\s|$)|$)',re.S)
cit=re.compile(r'(?:(第一部|第二部|第三部|第四部|第五部|本部)(?:の)?\s*)?(命題|定義|公理|要請)\s*([0-9]+)(?:\s*(?:の)?\s*(系|備考)\s*([0-9]+)?)?')
proofnames=re.compile(r'^(?:I|II|III|IV|V)[0-9]{1,2}(?:c[0-9]*|s[0-9]*|[A-Z][a-zA-Z0-9]*)?$')
direct=defaultdict(set)
with (p/'evidence/declaration-direct-edges.tsv').open(encoding='utf-8') as f:
    for row in csv.DictReader(f,delimiter='\t'):
        if row['position']=='body':
            direct[row['declaration']].add(row['direct_reference'])
with (p/'whole-main-current.tsv').open(encoding='utf-8') as f:
    book={row['命題']:row for row in csv.DictReader(f,delimiter='\t')}

reports=[]
for part,limit in size.items():
    source,= (repo/'publication'/'translation-source'/part).glob('Ethica-*.tex')
    tex=source.read_text(encoding='utf-8')
    hh=list(heads.finditer(tex))
    for n in range(1,limit+1):
        i,=[i for i,b in enumerate(hh) if (m:=claim.fullmatch(b[1])) and int(m[1])==n]
        until=i+1
        # Part I intermediate CNR headings are subdivisions of the same proof.
        if part=='I':
            while until<len(hh) and hh[until][1].startswith('CNR '):
                until+=1
        body=tex[hh[i].end():hh[until].start() if until<len(hh) else len(tex)]
        proof=translated.findall(body)
        if not proof and part=='III' and n==24:
            # Its one printed proof-direction sentence is under the same
            # Japanese heading as the proposition, not a separate block.
            inline=re.search(r'この命題は[^。]*方法で証明される。',body)
            if inline: proof=[inline.group()]
        found=set()
        for ptext in proof:
            for match in cit.finditer(ptext):
                full,kind,number,suffix,snum=match.groups()
                refpart=parts.get(full,part)
                sub={'命題':'','定義':'D','公理':'A','要請':'Post'}[kind]
                end={'系':'c','備考':'s','':''}[suffix or '']+(snum or '')
                found.add(f'{refpart}.{sub}{number}{end}')
                cursor=match.end()
                while continuation:=re.match(r'・\s*([0-9]+)(?:\s*(?:の)?\s*(系|備考)\s*([0-9]+)?)?',ptext[cursor:]):
                    extra,subtype,subno=continuation.groups()
                    found.add(f'{refpart}.{sub}{extra}'+{'系':'c','備考':'s',None:''}[subtype]+(subno or ''))
                    cursor+=continuation.end()
            if re.search('前命題|直前の命題',ptext) and n>1:
                found.add(f'{part}.{n-1}')
        key=f'{part}.{n}'
        index=book[key]
        decls=index['現行Lean宣言'].split(' / ')
        hit=[d for d in decls if d in direct]
        refs=sorted({t for d in hit for t in direct[d] if proofnames.fullmatch(t.rsplit('.',1)[-1])})
        reports.append((key,index['CNR行'],index['原文明示引用（収録分）'],len(proof),
            ' / '.join(sorted(found)),' / '.join(hit),' / '.join(refs)))
assert len(reports)==259
with (p/'citation-triage.tsv').open('w',encoding='utf-8',newline='') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(('命題','CNR行','既存原文欄','拾った主証明訳の区間数','訳文から拾った引用候補（原文未突合）',
                'Lean直接参照を抽出済みの現行宣言','Lean直接参照の命題名候補'))
    w.writerows(reports)
cnt=Counter()
for prop,_,src,n,refs,root,_ in reports:
    part=prop.split('.')[0]
    cnt[(part,'原文欄あり')]+=bool(src.strip())
    cnt[(part,'訳の区間を拾えた')]+=bool(n)
    cnt[(part,'引用候補あり')]+=bool(refs)
    cnt[(part,'現行宣言から直接参照を取得')]+=bool(root)
for part in size:
    print(part, {k:v for (pt,k),v in cnt.items() if pt==part})
print('Blank candidates do not establish absence of printed citations.')
