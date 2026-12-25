#!/usr/bin/env python3
"""Assemble the manuscript and retypeset translation, preserving link targets."""
import re
from collections import Counter
from pathlib import Path
import fitz

here = Path(__file__).resolve().parent
names = ['第一部　神について', '第二部　精神の本性と起源について',
         '第三部　感情の起源と本性について', '第四部　人間の隷属、あるいは感情の力について',
         '第五部　知性の力、あるいは人間の自由について']
limits = [36,49,59,73,42]
paths = [here/'article.pdf', *(here/'translation-build'/f'{p}.pdf' for p in ['I','II','III','IV','V'])]
out = here/'Ethica-JA-Translation-and-Formal-Audit.pdf'
docs = [fitz.open(path) for path in paths]
merged=fitz.open()
bookmarks=[]
count=Counter()
partstarts=[]
for k, src in enumerate(docs):
    start=len(merged)
    merged.insert_pdf(src, links=False)
    title='論文　スピノザ『エチカ』の論証' if k==0 else names[k-1]
    bookmarks.append([1,title,start+1])
    if k>0:
        partstarts.append(start+1)
        prop={}
        for p in src:
            for m in re.finditer(r'(?m)^[ \t]*命題[ \t]*(\d+)[ \t]*$',p.get_text()):
                prop.setdefault(int(m[1]),p.number+1)
        if sorted(prop)!=list(range(1,limits[k-1]+1)):
            raise RuntimeError((title,'missing proposition heading',set(range(1,limits[k-1]+1))-prop.keys()))
        for i in sorted(prop):
            bookmarks.append([2,'命題'+str(i),start+prop[i]])
    else:
        for level, label, page in src.get_toc():
            bookmarks.append([level+1,'論文：'+label if re.fullmatch(r'命題\d+',label) else label,start+page])
    for page in src:
        new=merged[start+page.number]
        for link in page.get_links():
            kind=link['kind']
            if kind in (fitz.LINK_GOTO,fitz.LINK_NAMED):
                if not 0<=link.get('page',-1)<len(src):
                    raise RuntimeError((paths[k],page.number,link))
                dest=src[link['page']]
                point=link.get('to',fitz.Point(0,0))
                if kind==fitz.LINK_NAMED:
                    point=point*dest.transformation_matrix
                new.insert_link({'kind':fitz.LINK_GOTO,'from':link['from'],'page':start+link['page'],
                    'to':fitz.Point(max(0,point.x),max(0,point.y))})
                count['internal']+=1
            elif kind==fitz.LINK_URI:
                new.insert_link({'kind':kind,'from':link['from'],'uri':link['uri']})
                count['external']+=1
            else:
                raise RuntimeError((paths[k],page.number,link))
merged.set_toc(bookmarks)
merged.set_metadata({'title':'スピノザ『エチカ』 日本語訳・証明木・Lean論証監査',
                     'subject':'全五部の日本語訳と、定義・公理・論証の対照'})
merged.save(out,garbage=4,deflate=True)
with fitz.open(out) as check:
    bookmarks_count=sum(bool(re.fullmatch(r'命題\d+',label)) for _,label,_ in check.get_toc())
    assert bookmarks_count==259
    links=[link for p in check for link in p.get_links()]
    assert sum(link['kind']==fitz.LINK_GOTO for link in links)==count['internal']
    assert sum(link['kind']==fitz.LINK_URI for link in links)==count['external']
    assert all(0<=link['page']<len(check) for link in links if link['kind']==fitz.LINK_GOTO)
    print(f'{len(check)} pages, {bookmarks_count} proposition bookmarks, {dict(count)}, section pages {partstarts}')
