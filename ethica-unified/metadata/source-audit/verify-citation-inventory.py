#!/usr/bin/env python3
"""Fail on incomplete/duplicate labels in the printed citation inventory."""
import csv
from collections import Counter
from pathlib import Path
import re

base = Path(__file__).resolve().parent
def records(name):
    with (base/name).open(encoding='utf-8', newline='') as data:
        return list(csv.DictReader(data, delimiter='\t'))

units = records('printed-citation-check.tsv')
keys = Counter((r['命題'],r['証明区分']) for r in units)
if any(n != 1 for n in keys.values()):
    raise SystemExit(f'duplicate proof unit: {[k for k,n in keys.items() if n!=1]}')
main = {key for key,kind in keys if kind=='主証明'}
expected = {f'{p}.{i}' for p,n in [('I',36),('II',49),('III',59),('IV',73),('V',42)] for i in range(1,n+1)}
if main != expected:
    raise SystemExit(f'expected all 259 mains, missing={expected-main}, extra={main-expected}')
for r in units:
    lines = re.fullmatch(r'(\d+)(?:–(\d+))?', r['CNR行'])
    if not lines or (lines[2] and int(lines[1])>int(lines[2])):
        raise SystemExit(f'invalid CNR locator: {r}')
for r in records('printed-unit-roots.tsv'):
    if (r['命題'],r['証明区分']) not in keys:
        raise SystemExit(f'root without exact printed proof unit: {r}')
print(f'原文引用の原簿: 主証明{len(main)}件、関連経路{len(units)-len(main)}件。')
