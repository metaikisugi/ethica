import Ethica.Closed.ReasonedEnds
import Ethica.Closed.RationalCertainty

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency) (A : F.asAgency.ConstitutionalContext)
  (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
  (K : KnowledgeRoutes F.N) (B : KnowledgeKindBridges F.N K R E)
  (C : ThroughIIConstitution.ReflectedCertaintyLaws (F.asAgency.atConstitution A) R)
  (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)

structure CertainUtilityLaws where
  goodHasActualRationalEvaluation :
    ∀ h y, F.V.evaluation.Good h y → ∃ i, U.evaluatesTarget h i y ∧
      F.M.FiniteDeterminate (F.N.ideaMode i) ∧ IsKind F.N K h i .second ∧ C.hasTruthInThisPerspective h i
  evaluatedGoodAsRationalUtility :
    ∀ h y i, F.V.evaluation.Good h y → U.evaluatesTarget h i y → U.understandsIn h i →
      C.certainOf h i → U.rationallyJudgesUseful h y

variable (L : CertainUtilityLaws F A R K C U)
include A R E X K B C L

theorem IV27Positive (h g y : F.M.Thing) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g)
    (good : F.V.evaluation.Good h y) :
    U.contributesToUnderstanding h y ∧ ∃ i k, U.evaluatesTarget h i y ∧
      C.certainOf h i ∧ F.M.ideatum k = .existence (F.N.ideaMode i) ∧ F.N.perceivesOccurrenceIdea h k := by
  let S := F.asAgency.atConstitution A
  obtain ⟨i,target,actualI,kind,inUs⟩ := L.goodHasActualRationalEvaluation h y good
  have truth := (S.II41 R E X K B h human finite.1 i).2 (.inl kind)
  obtain ⟨seen,adequate,_⟩ := B.b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea h i (.inl kind)
  obtain ⟨certain,k,tag,_,perceives,_,_⟩ := S.II43 R C h g i human finite.1 god actualI seen truth inUs
  have understands := U.b26AdequateDerivationIsUnderstanding h i seen adequate
  have judged := L.evaluatedGoodAsRationalUtility h y i good target understands certain
  exact ⟨F.V.IV26 U h y finite judged,i,k,target,certain,tag,perceives⟩

theorem IV27 (h g y : F.M.Thing) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g) :
    (F.V.evaluation.Good h y → U.contributesToUnderstanding h y) ∧
      (F.V.evaluation.Bad h y → U.impedesUnderstanding h y) := by
  constructor
  · exact fun good => (F.IV27Positive A R E X K B C U L h g y human finite god good).1
  · rintro ⟨z,good,blocks,known⟩
    have benefits := (F.IV27Positive A R E X K B C U L h g z human finite god good).1
    exact U.b27ObstructionInheritedOnlyForSpecifiedBenefit h y z blocks known benefits

end EthicaClosed.ThroughIVAgency
