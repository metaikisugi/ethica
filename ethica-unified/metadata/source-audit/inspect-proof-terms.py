#!/usr/bin/env python3
"""Extract the comparison evidence for the existing, supplemented edition.
The report has no automatic judgement about fidelity to the Latin.
"""
from pathlib import Path
import argparse, csv, re, subprocess, tempfile
from collections import defaultdict, deque

args = argparse.ArgumentParser()
args.add_argument('index',type=Path)
args.add_argument('output',type=Path)
a = args.parse_args()
a.output.mkdir(parents=True,exist_ok=True)
root = Path(__file__).resolve().parents[2]
with a.index.open(encoding='utf-8',newline='') as f:
    rows = list(csv.DictReader(f,delimiter='\t'))
audit_dir = Path(__file__).resolve().parent
with (audit_dir/'whole-main-current.tsv').open(encoding='utf-8',newline='') as f:
    current = {r['命題']:r['現行Lean宣言'].split(' / ') for r in csv.DictReader(f,delimiter='\t')}
if len(current) != 259 or any(not ns for ns in current.values()):
    raise SystemExit('The current catalogue must cover all 259 main propositions.')
with (audit_dir/'printed-unit-roots.tsv').open(encoding='utf-8',newline='') as f:
    units = list(csv.DictReader(f,delimiter='\t'))
names = {}
for row in rows:
    key = row['主命題']
    if key.split('.')[0] in {'II','III','IV','V'}:
        for n in re.split(r'[;；]',row['Lean宣言']):
            if n.strip():
                n=n.strip()
                if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',n):
                    raise SystemExit(f'Malformed declaration for {key}: {n}')
                names.setdefault(key,[]).append(n)
extras = ['EthicaPartII.Extended.II03OnlyInGodAsSubstance',
          'EthicaPartII.Extended.II03OnlyInGodRawUnderLocusLaw','EthicaPartII.Extended.II03OnlyInGodWithSharedInherence']
extra_file = Path(__file__).parent/'checked-updates.tsv'
with extra_file.open(encoding='utf-8',newline='') as f:
    updates = list(csv.DictReader(f,delimiter='\t'))
extras.extend(r['lean_declaration'] for r in updates)
extras.extend(['EthicaClosed.ThroughIIConstitution.II43ForPrimaryViaII20',
               'EthicaClosed.ThroughIIConstitution.II43CertaintyForIdentifiedReflection',
               'EthicaPartII.Extended.II32Agreement','EthicaPartII.Extended.II33FromAgreement',
               'EthicaClosed.ThroughIIIAgency.IV07WithActualCounterStateCause',
               'EthicaClosed.Audit.splitActUsesThoughtAttribute',
               'EthicaClosed.Audit.splitActualBodyAndLoveHaveDistinctCauses',
               'EthicaClosed.Audit.splitActualMindDerivesAnotherEssenceAndActs',
               'EthicaClosed.Audit.splitOldSuccessorLosesSameAttributeAtBody'])
extras.extend(['EthicaClosed.Audit.'+n for n in ['parallelIdeaModeInjective', 'parallelI28At', 'parallelII05Local', 'parallelII07Local', 'parallelBodyAndIdeaOrder', 'parallelFiniteIdeaLaws', 'parallelActualMindDerivesAnotherEssenceAndActs']])
extras.extend(['EthicaClosed.Audit.'+n for n in ['occurrenceI28', 'occurrenceFiniteIdeaLaws', 'occurrenceBridges', 'occurrenceParallelWitness', 'occurrenceFormalCauseIsOnlyThought', 'occurrenceFormalPredecessorUnique', 'occurrenceActualMindDerivesAnotherEssenceAndActs', 'parallelOccurrenceHasNoCompatibleCausalTarget']])
extras.extend(['EthicaClosed.Audit.'+n for n in ['featureProjectionFromThisAffection', 'featureConcreteDivineRoute', 'featureI28WithSameRank', 'featureFiniteIdeaLaws', 'featureOccurrenceBridges', 'featureSameSeedAdequatelyCausesSingularConclusion']])
extras.extend(['EthicaClosed.Audit.'+n for n in ['featureScopedDivineRecognition', 'featureRecognitionAndAdequateCauseUseSameSeed', 'featureIntellectualLoveActuallyOccurs', 'featureV42WithOperativeCoupling', 'featureV42WithoutCoupling', 'featureV42ComparativeAtThisResponse']])
extras.extend(['EthicaClosed.Audit.'+n for n in ['scopedI36Realized', 'scopedActualNatureKeepsMentalEffect', 'featureNoCrossAttributeDetermination', 'featureParallelEdgesRemainActual']])
if len(names)!=223:
    raise SystemExit(f'Expected 223 proposition records; found {len(names)}')
template = (audit_dir/'InspectProofTerms.lean.in').read_text(encoding='utf-8')
# Keep the original audit imports and add every import used by the
# generated main-theorem check so new scoped helpers are visible here.
template_imports = set(re.findall(r'^import [A-Za-z0-9_.]+$', template, flags=re.M))
main_imports = set(re.findall(r'^import [A-Za-z0-9_.]+$',
    (audit_dir/'CheckWholeMain.lean').read_text(encoding='utf-8'), flags=re.M))
template = '\n'.join(sorted(main_imports-template_imports)) + '\n' + template
all_names = list(dict.fromkeys([n for group in [*current.values(), *names.values()] for n in group]+extras+[r['lean_declaration'] for r in units]))
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)/'Inspect.lean'
    p.write_text(template.replace('ROOT_NAMES', ','.join('`'+n for n in all_names)),encoding='utf-8')
    targets = [m for m in re.findall(r'^import ([A-Za-z0-9_.]+)$', template, flags=re.M)
               if m == 'Ethica' or m.startswith('Ethica.')]
    build=subprocess.run(["lake","build",*dict.fromkeys(targets)],cwd=root,
      stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (a.output/'build.log').write_text(build.stdout,encoding='utf-8')
    if build.returncode: raise SystemExit(build.stdout[-12000:])
    acquired=subprocess.run(['lake','env','lean',str(p)],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (a.output/'proof-term-audit.log').write_text(acquired.stdout,encoding='utf-8')
    if acquired.returncode: raise SystemExit(acquired.stdout[-12000:])
edges = set(re.findall(r'AUDITEDGE\|(type|body)\|([^|\n]+)\|([^|\n]+)',acquired.stdout))
found = set(re.findall(r'AUDITROOT\|([^|\n]+)',acquired.stdout))
if found != set(all_names) or len(edges) < 223:
    raise SystemExit(f'Incomplete proof-term evidence: {set(all_names)-found}')
def write(name, header, rows):
    with (a.output/name).open('w',encoding='utf-8',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(header); w.writerows(rows)
write('declaration-direct-edges.tsv',['position','declaration','direct_reference'],sorted(edges))
write('proposition-roots.tsv',['proposition','lean_declaration'],
      sorted((pid,n) for pid,ns in current.items() for n in ns))
write('legacy-proposition-roots.tsv',['proposition','lean_declaration'],
      sorted((pid,n) for pid,ns in names.items() for n in ns))
write('audited-declaration-roots.tsv',['lean_declaration'],[(n,) for n in sorted(found)])
reverse = defaultdict(list)
for kind, user, used in edges:
    reverse[used].append((user,kind))
tracked = {n for ns in [*current.values(), *names.values()] for n in ns} | {r['lean_declaration'] for r in updates}
impact = []
for r in updates:
    target=r['lean_declaration']
    seen={target}
    todo=deque([(target, [])])
    while todo:
        x,path=todo.popleft()
        for user,kind in sorted(reverse[x]):
            if user in seen: continue
            seen.add(user)
            q=[f'{user} [{kind}]']+path
            if user in tracked: impact.append((target,user,len(q),' → '.join(q+[target])))
            todo.append((user,q))
write('updated-downstream-dependencies.tsv',['changed_declaration','tracked_user','distance','path_with_edge_locations'],sorted(impact))
legacy = []
for pid in sorted({r['proposition'] for r in updates}):
    for previous in names.get(pid,[]):
        seen={previous}
        todo=deque([(previous,0)])
        for body_pass in (True,False):
            if not body_pass:
                todo=deque([(previous,0)])
                seen={previous}
            while todo:
                x,steps=todo.popleft()
                for user,kind in sorted(reverse[x]):
                    if user in seen or (body_pass and kind!='body'): continue
                    seen.add(user)
                    todo.append((user,steps+1))
                    if user in tracked:
                        legacy.append((pid,previous,user,'body_only' if body_pass else 'body_or_type',steps+1))
write('legacy-downstream-to-recheck.tsv',['proposition','previous_declaration','user_to_align','reach','distance'],sorted(set(legacy)))
print(f'{len(current)} current propositions; {len(names)} legacy propositions; {len(found)} theorem roots; {len(edges)} direct project edges across the transitive closure; {len(impact)} downstream paths to reviewed or indexed roots')
