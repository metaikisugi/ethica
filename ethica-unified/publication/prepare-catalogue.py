#!/usr/bin/env python3
import csv,re
from pathlib import Path
home=Path(__file__).resolve().parent
ledger=list(csv.DictReader((home/'shared-premises.tsv').open(),delimiter='\t'))
files={'II':'Ethica-Part-II-JA-Proof-Trees-Working.tex','III':'Ethica-Part-III-JA-Opening.tex',
       'IV':'Ethica-Part-IV-JA-Reading.tex','V':'Ethica-Part-V-JA-Reading.tex'}
preamble='% SHARED-PREMISES-BEGIN'
endmark='% SHARED-PREMISES-END'
assert len({row['label'] for row in ledger})==len(ledger)
refs={
 'II.3':'II-1 II-1b','II.6':'II-2','II.5':'II-2 II-3','II.7':'II-4',
 'II.9c':'II-5 II-6','II.12':'II-7','II.13':'II-8','II.15':'II-9','II.16c1':'II-16a','II.22':'II-4','II.26':'II-26a II-26b','II.26c':'II-26b II-26c','II.29c':'II-29a',
 'III.1':'III-1 III-2 III-2b III-3 III-4 III-6','III.2':'III-02a III-02b III-02c','III.3':'III-5','III.14':'III-14a','III.15':'III-14a III-15a','III.15c':'III-15b','III.16':'III-16a III-15b','III.17':'III-16a III-15b III-17a',
 'III.18':'III-18a','III.19':'III-19a III-19b III-19c III-19d III-19e','III.20':'III-20a III-20b III-19d','III.21':'III-21a III-21b','III.22':'III-22a',
 'III.23':'III-23a III-19e III-21a III-21b','III.24':'III-22a','III.25':'III-25a III-25b III-25c III-25d','III.26':'III-25a III-25b III-25c III-25d',
 'III.27':'III-27a III-27b','III.27c1':'III-27a III-27b III-27c1 III-22a','III.27c3':'III-27a III-27b III-27c3a III-27c3b',
 'III.28':'III-28a III-28b III-19a','III.29':'III-29a III-29b III-29c III-29d','III.30':'III-30a',
 'III.31':'III-31a III-31b III-31d III-31e','III.31c':'III-31c','III.32':'III-32a III-32b','III.33':'III-33a III-33b',
 'III.34':'III-34a III-34b III-34c III-34d','III.35':'III-35a',
 'III.38':'III-38a III-38b III-38c','III.40':'III-40a','III.41':'III-40a',
 'III.42':'III-42a III-42b','III.43':'III-43a',
 'III.44':'III-38a III-38b III-38c','III.45':'III-45a III-45b','III.46':'III-46a III-16a',
 'III.48':'III-48a','III.49':'III-48a III-49a','III.51':'III-51a','III.52':'III-52a III-52b',
 'III.56':'III-56a III-56b','III.57':'III-57a III-57b','III.58':'III-53a III-58a III-58b III-58c','III.59':'III-59a',
 'III.53':'III-53a III-53b','III.54':'III-54a','III.55':'III-54a III-55a III-55b',
 'IV.1':'IV-01a IV-01b','IV.2':'IV-02a','IV.4':'IV-04a IV-04b IV-04c IV-04d IV-04e IV-04f IV-04g',
 'IV.5':'IV-05a IV-05b IV-05c IV-05d','IV.6':'IV-05b IV-05c IV-05d IV-06a IV-06b IV-06c',
 'IV.7':'IV-07a IV-07b IV-07c IV-07d','IV.7c':'IV-07a IV-07b IV-07c IV-07d',
 'IV.8':'IV-08a IV-08b IV-08c IV-08d',
 'IV.9':'IV-09a IV-09b IV-09d','IV.9c':'IV-09a IV-09b IV-09d IV-09ca','IV.10':'IV-09a IV-09b IV-10a',
 'IV.11':'IV-09a IV-09b IV-09d IV-11a IV-11b','IV.12':'IV-09a IV-09b IV-12a IV-12b IV-12d','IV.12c':'IV-09a IV-09b IV-09d IV-09ca IV-10a IV-12a IV-12b IV-12d IV-12ca',
 'IV.13':'IV-09a IV-09b IV-12b IV-12d IV-13a',
 'IV.14':'IV-01b IV-14a IV-14b IV-14c',
 'IV.15':'IV-15a IV-15b IV-15c IV-15d',
 'IV.16':'IV-16a IV-16b IV-16c','IV.17':'IV-16a IV-16b IV-16c',
 'IV.18':'IV-18a IV-18b IV-18c IV-18d',
 'IV.19':'IV-19a IV-19b IV-19c IV-19d','IV.20':'IV-20a IV-20b','IV.21':'IV-21a IV-21b',
 'IV.22':'IV-22a IV-22b IV-22d',
 'IV.25':'IV-25a','IV.26':'IV-26a IV-26b IV-26c IV-26d IV-3 IV-4',
 'IV.27':'IV-27a IV-27b IV-27c IV-26b','IV.28':'IV-28a IV-28b IV-28c IV-28d IV-28e IV-28f IV-28g IV-27a IV-27b',
 'IV.29':'IV-29a IV-29b IV-29c IV-29d','IV.30':'IV-30a IV-30b','IV.31':'IV-30a IV-30b IV-31a IV-31b IV-31d IV-31e','IV.31c':'IV-29a IV-29b IV-29c IV-30a IV-31a IV-31b IV-31d IV-31e IV-31ca IV-31cb IV-31cc IV-31cd IV-31ce',
 'IV.36':'IV-36a IV-36b','IV.37':'IV-37a IV-37b IV-37c IV-37d','IV.37a':'IV-37aa IV-37ad IV-37ai IV-37ae IV-37ar','IV.38':'IV-38a IV-38b IV-38c IV-38d IV-38e','IV.39':'IV-39a IV-39b IV-39c','IV.39s':'IV-39b','IV.40':'IV-40a IV-40b IV-40c','IV.41':'IV-41a IV-41b IV-41c IV-41d','IV.42':'IV-42a IV-42b IV-39a','IV.43':'IV-43a IV-43b IV-43c','IV.44':'IV-44a IV-44b IV-44c IV-44d IV-44e IV-44f','IV.45':'IV-45a IV-45b IV-45c','IV.45c1':'IV-45c1 IV-45a IV-45b IV-45c','IV.45c2':'IV-45c2a IV-45c2b IV-45c2c IV-45a IV-45b','IV.46':'IV-46a IV-46b IV-46c','IV.47':'IV-47a IV-47b IV-47c IV-47d','IV.48':'IV-48a IV-48b','IV.49':'IV-49a IV-49b IV-49c','IV.50':'IV-50a IV-50b','IV.50c':'IV-50c IV-50a IV-50b','IV.51a':'IV-51aa IV-51ab','IV.52':'IV-52a IV-52b IV-52c IV-52d IV-52e IV-52f','IV.54':'IV-54a','IV.55':'IV-55a IV-55b','IV.56':'IV-55a IV-55b IV-56a IV-56b IV-56c IV-56d','IV.56c':'IV-56ca','IV.57':'IV-57a IV-57b IV-57c','IV.58':'IV-58a IV-58b','IV.59':'IV-59a IV-59b IV-59c IV-59d IV-59e','IV.59a':'IV-59aa IV-59ab IV-59e','IV.60':'IV-60a IV-60b IV-60c','IV.61':'IV-61a IV-61b','IV.63c':'IV-63ca IV-63cb IV-63cc IV-61a IV-61b','IV.64':'IV-64a','IV.64c':'IV-64a','IV.65':'IV-65a IV-65b','IV.65c':'IV-65ca IV-65a IV-65b','IV.66':'IV-66a IV-66b IV-65a IV-65b','IV.66c':'IV-66ca IV-66cb IV-65a IV-65b','IV.67':'IV-67a IV-67b','IV.68':'IV-68a IV-68b IV-68c IV-64a','IV.68s':'IV-68sa','IV.69':'IV-69a','IV.69c':'IV-69a IV-69ca','IV.70':'IV-70a','IV.70s':'IV-70sa','IV.71':'IV-71a IV-71b IV-71c IV-71d IV-71e','IV.72':'IV-72a IV-72b IV-72c IV-72d','IV.73':'IV-73a IV-73b IV-73c IV-73d','IV.73s':'IV-37a IV-37b IV-46a IV-46b IV-46c',
 'IV.35':'IV-35a IV-35b IV-35c','IV.35c1':'IV-35c1 IV-31cd','IV.35c2':'IV-35c2 IV-31cd',
 'IV.32':'IV-32a IV-32b','IV.33':'IV-33a IV-33b','IV.34':'IV-34a IV-30b','IV.34s':'IV-34b IV-34c IV-30a IV-30b',
 'IV.22c':'IV-1 IV-22cp1 IV-22cp2','IV.23':'IV-2 IV-3','IV.24':'IV-1 IV-3 IV-4',
 'V.1':'V-01a V-01b','V.2':'V-02a','V.3':'V-03a','V.3c':'V-03ca V-03cb','V.4':'V-04a','V.4c':'V-04ca','V.5':'V-05a V-05b V-05c V-05d V-05e','V.6':'V-06a V-06b','V.7':'V-07a V-07b V-07c','V.8':'V-08a V-08b','V.9':'V-09a V-09b V-09c V-09d V-09e','V.10':'V-10a V-10b','V.11':'V-08a V-08b V-11a','V.12':'V-12a V-12b','V.14':'V-14a V-04a','V.15':'V-14a V-15a V-15b','V.16':'V-16a V-16b V-16c V-16d V-14a V-15a','V.17':'V-17a V-17b V-17c','V.17c':'V-17a V-17b V-17c','V.18':'V-18a V-18b','V.18c':'V-18a V-18b','V.19':'V-17a V-17b V-17c V-19a','V.20':'V-20a V-20b V-20c V-08a V-08b','V.21':'V-21a V-21b V-21c','V.24':'V-24a V-24b','V.25':'V-25a V-25b','V.26':'V-26a V-26b','V.27':'V-27a V-27b V-27c V-27d','V.28':'V-28a V-28b V-28c','V.32':'V-5 V-6','V.22':'V-1','V.31':'V-2 V-3 V-4','V.32c':'V-5 V-6 V-32ca',
 'V.33':'V-7 V-8','V.34':'V-9 V-10','V.35':'V-11 V-12','V.36':'V-13',
 'V.37':'V-14 V-15','V.38':'V-38a V-38b V-38c V-38d','V.39':'V-39a','V.40':'V-40a V-40b V-40c','V.40c':'V-40ca V-40cb V-40cc','V.41':'V-41a','V.42':'V-16 V-17 V-42a V-42c V-42d V-42e','V.42x':'V-42xa'}
assert {'SB-'+k for v in refs.values() for k in v.split()}=={r['label'] for r in ledger}
for part, name in files.items():
    path=home/'translation-source'/part/name
    src=path.read_text()
    begin=src.find(preamble)
    if begin>=0:
        end=src.index(endmark,begin)+len(endmark)
        src=src[:begin]+src[end:]
    rows=[r for r in ledger if r['part']==part]
    rtex=[preamble,r'\clearpage\section{本部の共通補完条件}',
          '赤字の番号は補完条件への参照である。一行を一個の独立な公理とは数えない。複数の命題で同じ条件を使う場合は、同じ番号で参照する。',
          '']
    for row in rows:
        field=row['field'].split('.')[-1]
        proofsrc=(home.parent/row['source']).read_text().splitlines()
        candidates=[j for j,ln in enumerate(proofsrc,1) if re.match(r'^\s+'+re.escape(field)+r'\s*:',ln)]
        if len(candidates)>1:
            owner=row['field'].split('.')[-2]
            def containing_structure(j):
                for ln in reversed(proofsrc[:j-1]):
                    m=re.match(r'^structure\s+(\S+)',ln)
                    if m:
                        return m[1]
                return None
            candidates=[j for j in candidates if containing_structure(j)==owner]
        assert len(candidates)==1,(row['label'],row['source'],row['field'],candidates)
        line=candidates[0]
        key=row['label']; tag=f'\\hyperlink{{{key}}}{{\\text{{{key}}}}}'
        if row['match'] and tag not in src:
            # No ad hoc relabeling of an older proof block: only currently
            # checked material (plus the separately edited V.34) may change.
            def link_block(m):
                return m[0].replace(r'\color{added}\text{'+row['match']+'}', r'\color{added}'+tag)
            src=re.sub(r'(?ms)^% Current-checked .*?(?=^\\(?:Needspace|subsection|subsubsection)|\Z)',link_block,src)
            if part=='V' and row['match'] in ('受動の分類','同時点の現前像'):
                src=src.replace(r'\color{added}\text{'+row['match']+'}',r'\color{added}'+tag)
        rtex.extend((rf'\Needspace{{4\baselineskip}}\hypertarget{{{key}}}{{}}\textbf{{{key}　{row["role"]}}}\par',
                     row['note']+r'\par',rf'{{\footnotesize\texttt{{\detokenize{{{row["source"]}:{line}}}}}}}\par',
                     rf'{{\footnotesize\texttt{{\detokenize{{{row["field"]}}}}}}}\par',''))
    if part=='V' and '% Current-checked V.34\n' not in src:
        anchor=r'\subsection*{命題34}'
        src=src.replace(anchor,anchor+'\n% Current-checked V.34\n',1)
    def attach_fields(m):
        key=m.group(1)
        if key not in refs:
            return m[0]
        links="・".join(r'\hyperlink{SB-'+x+'}{SB-'+x+'}' for x in refs[key].split())
        return m[0]+r'\textbf{共通補完の参照}\quad '+links+r'\par'+'\n'
    src=re.sub(r'(?m)^% begin-formula-fields\n.*?\n% end-formula-fields\n','',src)
    def account(m):
        value=attach_fields(m)
        return m[0] if value==m[0] else m[0]+'% begin-formula-fields\n'+value[len(m[0]):]+'% end-formula-fields\n'
    src=re.sub(r'(?m)^% Current-checked ([A-Z]+\.\d+[a-z]?)\n',account,src)
    rtex.append(endmark)
    src=src.replace(r'\end{document}','\n'+'\n'.join(rtex)+'\n'+r'\end{document}')
    path.write_text(src)
print(f'{len(ledger)} traceable premise fields')
