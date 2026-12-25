#!/usr/bin/env python3
"""Verify the reduced II.33 route does not pull in II.32's truth conversion."""
import csv
from collections import defaultdict
from pathlib import Path

p = Path(__file__).parent/'evidence'/'declaration-direct-edges.tsv'
edges = defaultdict(set)
with p.open(encoding='utf-8', newline='') as file:
    for e in csv.DictReader(file, delimiter='\t'):
        edges[e['declaration']].add(e['direct_reference'])

reduced = 'EthicaPartII.Extended.II33FromAgreement'
wrapper = 'EthicaClosed.ThroughIIConstitution.II33'
agreement = 'EthicaPartII.Extended.II32Agreement'
assert reduced in edges and wrapper in edges
def closure(root):
    seen, todo = set(), [root]
    while todo:
        t = todo.pop()
        if t not in seen:
            seen.add(t)
            todo.extend(edges[t] - seen)
    return seen

for root in [reduced,wrapper]:
    uses = closure(root)
    assert agreement in uses, root
    assert not any(x.endswith(('.b32AgreementIsSufficientForTruthOnDivineScope','.II32'))
                   for x in uses), root
assert 'EthicaPartII.TruthBridges' not in closure(reduced)
print('II.33 reduced theorem and current wrapper use agreement without invoking scoped agreement-to-truth.')
