#!/usr/bin/env python3
"""Account for each ledger row without confusing checked model fields with theorem use.

The Lean probes spell the structure projection explicitly. Each is applied to a
field of the SAME named guarded profile, with no branch assumptions about the
two guards. Unknown rows are untested, not counterexamples.
"""
import csv
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parent
root = base.parents[2]
ledger = root / "publication" / "shared-premises.tsv"

# Keys use the catalogue's spelling; values identify the actual Lean type and
# an implementation on the shared guarded vocabulary, never an isolated fixture.
owners = {
    "SubstantialInherenceLaws": ("EthicaPartI", "(jointE body self).rootII.inherence"),
    "FormalExplanationLaws": ("EthicaClosed", "(jointE body self).rootII.explanation"),
    "ExistenceIdeaCoverage": ("EthicaClosed", "(jointE body self).rootII.representation"),
    "ObjectOccurrenceBridges": ("EthicaPartII", "(jointE body self).occurrence"),
    "MindPartBridges": ("EthicaPartII", "(jointE body self).mindPart"),
    "MindBodyBridges": ("EthicaPartII", "(jointE body self).mindBody"),
    "LocalAffectParallelism": ("EthicaClosed.ThroughII", "(show (jointE body self).rootII.LocalAffectParallelism from dualGuardedAffectOrder body)"),
    "AttrDeterminationBridges": ("EthicaPartIII", "(show EthicaPartIII.AttrDeterminationBridges (jointE body self).rootII.N from dualGuardedAttribution body)"),
    "ScopedAgencyLaws": ("EthicaClosed", "(jointIV body self).agency"),
    "PracticalBridges": ("EthicaPartIV", "(jointE body self).toThroughIVVirtue.practicalLaws"),
    "ThroughVEternal": ("EthicaClosed", "(jointE body self)"),
}

contexts = {
    "Agreement": (
        "旧文脈では同時搭載不可",
        "dualGuardedLegacyAgreementImpossible",
        "本体が身体上の善を精神の形式的存在原因に移す。この台では延長と思惟の分離と衝突する。各条項の独立な矛盾ではない。"),
    "IntuitiveCausalLaws": (
        "旧文脈では同時搭載不可",
        "dualGuardedLegacyII47ContextImpossible",
        "旧構造体が索引に取る第二部命題47の文脈を、この台では作れない。個々の条項の矛盾ではない。別経路は条件付き。"),
    "SharedUsefulnessLaws": (
        "旧文脈では同時搭載不可",
        "dualGuardedSharedUsefulnessIndexedContextImpossible",
        "この補完の型は旧来の一致の構造体を前提とする。この記録ではその構造体が成立しないため載せられないが、各条項を単独で反証したわけではない。"),
    "PassiveAgreementLaws": (
        "旧文脈では同時搭載不可",
        "dualGuardedPassiveAgreementIndexedContextImpossible",
        "旧来の一致の構造体を型の前提に取るため、この記録で構造体を組めない。作用ごとの限定した別経路は成立する。"),
    "HighestCognitionLaws": (
        "旧文脈では同時搭載不可",
        "dualGuardedIV28HighestCognitionContextImpossible",
        "神を直接対象とする観念を実践的な善とする一条が成立しないため、この記録に構造体全体を載せられない。当項目が単独で矛盾するという判定ではない。"),
}

refutations = {
    "HighestCognitionLaws.divineKnowledgeHere": (
        "同一記録で当の条項を反証",
        "dualGuardedIV28DivineKnowledgeFieldFalse",
        "この記録では神の存在を表す十全な観念はあるが、当人にとっての実践的な善には属さない。善の対象を表す関係の選び方にかかわらず、この条項には反例がある。"),
}

with ledger.open(encoding="utf-8", newline="") as file:
    rows = list(csv.DictReader(file, delimiter="\t"))
assert len({row["label"] for row in rows}) == len(rows)
assert not (owners.keys() & contexts.keys())

def split(row):
    return row["field"].rsplit(".", 1)

def probe(row):
    owner, field = split(row)
    space, dest = owners[owner]
    assert re.fullmatch(r"[A-Za-z0-9_.]+", row["field"])
    return f"{space}.{owner}.{field} {dest}"

verb = sys.argv[1]
if verb == "emit":
    print(r"""
namespace EthicaClosed.Audit.CompositeRecall
abbrev jointE (body self : Prop) := (dualGuardedThroughVKnowledge body self).toThroughVEternal
abbrev jointIV (body _self : Prop) := dualGuardedThroughIV body

-- These connect the practical/agency and epistemic records with
-- definitional equality, rather than just a common object type.
example (body self : Prop) :
    (jointIV body self).V = (jointE body self).toThroughIVVirtue := rfl
example (body self : Prop) :
    (jointE body self).constitutionLayer = dualEssenceThroughII13 body := rfl
section
variable (body self : Prop)
""")
    for owner, (_, evidence, _) in contexts.items():
        print(f"#check @{evidence}")
        print(f'#eval "ETHICA-CONTEXT|{owner}"')
    for field, (_, evidence, _) in refutations.items():
        print(f"#check @{evidence}")
        print(f'#eval "ETHICA-REFUTATION|{field}"')
    for row in rows:
        if split(row)[0] in owners:
            print(f"#check {probe(row)}")
            print(f'#eval "ETHICA-JOINT|{row["label"]}"')
    print("end\nend EthicaClosed.Audit.CompositeRecall")
elif verb == "verify":
    log = Path(sys.argv[2]).read_text()
    observed = re.findall(r"ETHICA-JOINT\|([A-Za-z0-9-]+)", log)
    expected = [row["label"] for row in rows if split(row)[0] in owners]
    assert observed == expected, (observed, expected)
    assert re.findall(r"ETHICA-CONTEXT\|([A-Za-z0-9.]+)", log) == list(contexts)
    assert re.findall(r"ETHICA-REFUTATION\|([A-Za-z0-9.]+)", log) == list(refutations)
    assert set(refutations) <= {r["field"] for r in rows}
    out = base / "joint-premise-compatibility-ja.tsv"
    with out.open("w", encoding="utf-8", newline="") as file:
        w = csv.writer(file, delimiter="\t", lineterminator="\n")
        w.writerow(("番号", "部", "Leanフィールド", "同時搭載の状態", "照合先", "意味"))
        for row in rows:
            owner, _ = split(row)
            if owner in owners:
                tail = ("同一記録から射影を型検査", probe(row),
                        "同じ二人の記録。原文による導出や、全命題での必要性を示す検査ではない。")
            elif row["field"] in refutations:
                tail = refutations[row["field"]]
            elif owner in contexts:
                tail = contexts[owner]
            else:
                tail = ("この台では未検査", "", "未検査は不成立を意味しない。")
            w.writerow((row["label"], row["part"], row["field"], *tail))
    false = sum(r["field"] in refutations for r in rows)
    blocked = sum(split(r)[0] in contexts and r["field"] not in refutations for r in rows)
    print(f"Joint premise fields: {len(expected)} checked projections across {len(owners)} structures; "
          f"{false} exact field refutations; {blocked} other rows in blocked contexts; "
          f"{len(rows)-len(expected)-false-blocked} untested.")
else:
    raise SystemExit("Use emit or verify.")
