#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Ethica.Closed.FeatureAttributeSeparation Ethica.Closed.FeatureFreedomModel Ethica.Closed.DivineFeatureOccurrenceModel Ethica.Closed.AlignedOccurrenceModel Ethica.Closed.ParallelChainModel Ethica.Closed.SplitAttributeModel Ethica.Closed.CounterPassionScopeAudit Ethica.Closed.ReflectionScopeAudit Ethica.Closed.ComprehensiveContentAudit Ethica.Closed.JoinedEternalModel Ethica.Closed.JoinedSeedAudit Ethica.Closed.FreedomFromIntuition Ethica.Closed.PreservedCognition Ethica.Closed.BodilyPrincipalLove Ethica.Closed.AffectionPerception Ethica.Closed.ReflexiveThought Ethica.Closed.ReflectivePerception Ethica.Closed.FiniteEpistemicScope Ethica.Closed.DurationKnowledge Ethica.Closed.TruthAndError Ethica.Closed.CommonUnderstanding Ethica.Closed.RationalCertainty Ethica.Closed.DivineKnowledgeAndVolition Ethica.Closed.EmbodiedEffort Ethica.Closed.AssociatedAffects Ethica.Closed.TemporalImages Ethica.Closed.SocialResponses Ethica.Closed.ImitatedAffects Ethica.Closed.PracticalImages Ethica.Closed.ReciprocalImages Ethica.Closed.AffectiveComparisons Ethica.Closed.AffectiveReversals Ethica.Closed.GratitudeAndConflict Ethica.Closed.TransferredAffects Ethica.Closed.AttributionAndVariation Ethica.Closed.SelfContemplation Ethica.Closed.ActiveAffectAudit Ethica.Closed.PassivityFoundations Ethica.Closed.FinitePassivity Ethica.Closed.PassionStrength Ethica.Closed.CounterPassion Ethica.Closed.ConsciousEvaluation Ethica.Closed.ComparativePresence Ethica.Closed.PracticalIndependence Ethica.Closed.ModalComparativePresence Ethica.Closed.RememberedComparison Ethica.Closed.EvaluativeRestraint Ethica.Closed.CompetingDesire Ethica.Closed.ComparativeDesire Ethica.Closed.DesireByValence Ethica.Closed.PracticalJudgments Ethica.Closed.ReasonedEnds Ethica.Closed.HighestCognition Ethica.Closed.SharedUsefulness Ethica.Closed.PassionOpposition Ethica.Closed.RationalAgreement Ethica.Closed.CommonHighestGood Ethica.Closed.RationalConcern Ethica.Closed.SharedGoodConcern Ethica.Closed.BodilyAptitude Ethica.Closed.OrganizationalContinuity Ethica.Closed.ActiveFavor Ethica.Closed.RationalSelfSatisfaction Ethica.Closed.SelfLimitationAffects Ethica.Closed.DistortedSelfKnowledge Ethica.Closed.PraiseAndCompany Ethica.Closed.ReasonForSameOperation Ethica.Closed.ScopeOfDesire Ethica.Closed.ScopedRationalEffort Ethica.Closed.OperativeCommonAttribute Ethica.Closed.RationalTimeAndFear Ethica.Closed.AwarenessAndChoice Ethica.Closed.ChoiceAcrossTime Ethica.Closed.FreeLifeAndAdequacy Ethica.Closed.CourageAndGifts Ethica.Closed.FriendshipAndFidelity Ethica.Closed.FreedomWithOthers Ethica.Closed.AffectOrderAndDetachment Ethica.Closed.CausalUnderstandingOfAffects > publication/build-lean.log 2>&1
python3 publication/sync-translation.py
python3 publication/prepare-connected-status.py
lake env lean publication/CheckTranslation.lean > publication/translation-signatures.txt
lake env lean publication/ValidatePaper.lean > publication/signatures.txt
if grep -Eiq '(warning:|error:|sorryAx)' publication/signatures.txt; then exit 1; fi
python3 - <<'AUDIT'
from pathlib import Path
src = Path("publication/ValidatePaper.lean").read_text() + "\n" + Path("publication/CheckTranslation.lean").read_text()
imports = [ln for ln in src.splitlines() if ln.startswith("import ")]
names = list(dict.fromkeys(ln.split("@", 1)[1] for ln in src.splitlines() if ln.startswith("#check @")))
Path("publication/CheckPaperAxioms.lean").write_text("\n".join(imports + ["#print axioms " + n for n in names]) + "\n")
AUDIT
lake env lean publication/CheckPaperAxioms.lean > publication/axioms.txt
python3 - <<'AUDIT'
from pathlib import Path
import re
report = Path("publication/axioms.txt").read_text()
expected = Path("publication/CheckPaperAxioms.lean").read_text().count("#print axioms ")
records = re.findall(r"'[^']+' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report)
assert len(records) == expected, "Incomplete axiom report"
assert all(not (set(x.strip() for x in rec.split(",") if x.strip()) -
    {"propext","Quot.sound","Classical.choice"}) for rec in records), report
AUDIT
python3 - <<'SIG'
from pathlib import Path
import re
p=Path('publication')
def pieces(filename):
    return re.split(r'(?m)(?=^(?:Ethica|def Ethica)[^\n]+\s:)',(p/filename).read_text())
present={x.split(' :',1)[0] for x in pieces('signatures.txt') if x.strip()}
total=pieces('translation-signatures.txt')
assert all(x.startswith(('EthicaClosed.', 'EthicaPure.Audit.i29','EthicaPartI.Audit.i33','EthicaPartI.Audit.i18CanHoldWithoutB57Coverage', 'EthicaPartI.Extended.I07FromObtaining','EthicaPartI.Audit.i24EquivalentToProducedClassification','EthicaPartI.Audit.i25TwoBridgesAgreeAtSharedPair','EthicaPartI.Audit.i27EquivalentToSomeCauseAtAttempt','EthicaPartI.Audit.i29OperationInvariantWhenBothCasesAttempt', 'EthicaPartII.Extended.', 'EthicaPartII.Vocabulary.II13DirectUniquenessFromUniquePrimary', 'EthicaPartII.II21TagAndActualSufficeForReflectionUnion', 'EthicaPartII.singleRequiredCoordinateSuffices','EthicaPartII.missingOtherCoordinateSurvives','EthicaPartIV.Extended.IV31cRanks', 'EthicaPartV.Extended.V19OpposingAimsFromRepresentedLoss', 'EthicaPartV.Extended.V19LocalCoherenceThroughIII05', 'EthicaPartIII.AssociatedPower.III53JoyCriterionForAttributedAdvance', 'EthicaPartIII.AssociatedPower.III53StrictContributionOrderAfterOtherEffects')) for x in total if x.strip())
(p/'translation-signatures-extra.txt').write_text(''.join(x for x in total if x.strip() and x.split(' :',1)[0] not in present))
# Preserve the checker output verbatim in the raw TXT files; cap
# display-only indentation so very deeply nested types remain on-page.
for raw,out in [('signatures.txt','signatures-typeset.txt'),
                ('translation-signatures-extra.txt','translation-signatures-typeset.txt')]:
    t=(p/raw).read_text()
    (p/out).write_text(re.sub(r'(?m)^ {13,}','            ',t))
SIG
if [[ "${1:-}" == "--audit-only" ]]; then
  python3 publication/prepare-catalogue.py
  exit 0
fi
python3 - <<'COUNTS'
from pathlib import Path
import csv,re
p = Path("metadata/source-audit")
r = re.findall(r"(?m)^'[^']+' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",(p/"whole-main-axioms.log").read_text())
assert len(r)==(p/"CheckWholeMain.lean").read_text().count("#print axioms ")
assert r and all(set(x.strip() for x in a.split(",") if x.strip()) <= {"propext","Classical.choice","Quot.sound"} for a in r)
with (p/"evidence/audited-declaration-roots.tsv").open() as f:
    roots=[a["lean_declaration"] for a in csv.DictReader(f,delimiter="\t")]
assert len(r) <= len(roots)==len(set(roots))
Path("publication/verified-counts.tex").write_text(
    r"\newcommand{\VerifiedMainDeclarations}{"+str(len(r))+"}\n"
    +r"\newcommand{\VerifiedGraphRoots}{"+str(len(roots))+"}\n")
COUNTS
cd publication
export TEXMFVAR="${TEXMFVAR:-$PWD/.texmf-var}" TEXMFCONFIG="${TEXMFCONFIG:-$PWD/.texmf-config}"
if ! kpsewhich -format=fmt xelatex.fmt >/dev/null 2>&1; then
  tree=/usr/share/texlive/texmf-dist
  if [[ -d "$tree" ]]; then
    export TEXMF="$tree" TEXINPUTS=".:$tree/tex//:" TEXFONTS=".:$tree/fonts//:"
    export OPENTYPEFONTS=".:/usr/share/texmf/fonts/opentype//:$tree/fonts/opentype//:"
    mkdir -p .tex-engine/cache
    export XDG_CACHE_HOME="$PWD/.tex-engine/cache" TEXFORMATS="$PWD/.tex-engine:"
    if [[ ! -f .tex-engine/xelatex.fmt ]]; then
      (cd .tex-engine && xelatex -ini -etex -interaction=nonstopmode -halt-on-error -jobname=xelatex -progname=xelatex xelatex.ini > init.log 2>&1)
    fi
  fi
fi
: > build-tex.log
stable=false
previous=
for pass in 1 2 3 4 5; do
  xelatex -interaction=nonstopmode -halt-on-error article.tex >>build-tex.log 2>&1
  current=$(sha256sum article.toc article.aux article.out | cut -d' ' -f1)
  if [[ $pass -ge 3 && "$current" == "$previous" ]]; then
    stable=true
    break
  fi
  previous=$current
done
if [[ "$stable" != true ]]; then
  printf 'article metadata did not stabilize after five passes\n' >&2
  exit 1
fi
pdffonts article.pdf > fonts.txt
