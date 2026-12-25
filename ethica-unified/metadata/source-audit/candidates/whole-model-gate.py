#!/usr/bin/env python3
"""Join the source audit and the checked candidate model by proposition."""
from collections import Counter
from pathlib import Path
import csv
import io

here = Path(__file__).resolve().parent
def read(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))
source = read(here.parent / "whole-main-current.tsv")
coverage = read(here / "composite-model-coverage-v102.tsv")
index = {r["命題"]: r for r in coverage}
assert len(source) == len(coverage) == len(index) == 259
assert {r["命題"] for r in source} == set(index)
out = io.StringIO()
tabs = csv.writer(out, delimiter="\t", lineterminator="\n")
tabs.writerow(("命題", "CNR行", "原文明示引用", "原文の局所判定", "当のステップの不足または検査範囲",
               "局所検査で認める根拠", "局所根拠のLean宣言", "共通モデルの検査状態",
               "共通モデル根拠のLean宣言", "既存の照合経路", "共通モデルの未解決事項の扱い"))
summary = Counter()
for r in source:
    p = r["命題"]
    status = index[p]["共通モデルで別掲する検査の種類"]
    names = index[p]["Lean宣言（共通モデル）"]
    if status == "同一拡張モデルに全称定理を適用":
        state, note = "拡張層の全称定理を適用", "同一モデルで検証済み。原文のみからの導出や全五部での同時充足は別。"
        assert names
    elif status == "個別の対応宣言を未登録":
        state, note = "モデル対応未登録", "現行の照合経路を共通モデルへ移せるかを未判定。未登録は論理的な不足の証明ではない。"
        assert not names
    else:
        state = "実例・部分経路・限界あり"
        note = f"{status}。主命題の全称形がこのモデルで成立することとは別。"
        assert names
    summary[(p.split(".")[0],state)] += 1
    tabs.writerow((p,r["CNR行"],r["原文明示引用（収録分）"],r["原文局所判定"],
                   r["局所検査の不足"],r["局所検査で認める根拠"],r["局所検査の根拠宣言"],
                   status,names,r["現行Lean宣言"],note))
(here / "whole-model-gate-ja.tsv").write_text(out.getvalue(), encoding="utf-8")
cols = ["拡張層の全称定理を適用","実例・部分経路・限界あり","モデル対応未登録"]
print("部\t"+"\t".join(cols))
for part in ("I","II","III","IV","V"):
    print(part,*[summary[(part,c)] for c in cols],sep="\t")
assert sum(summary.values())==259
