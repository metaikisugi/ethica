import Ethica.PartII.II30II31

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M)

structure TruthBridges where
  referredToGodAsComplete : M.Idea → Prop
  adequacyInMind : M.Idea → M.Thing → Prop
  positiveFormOfError : M.Thing → M.Idea → Prop
  b32DivineIdeaHasScopedCausalMatch :
    ∀ i, referredToGodAsComplete i →
      ∃ c j, M.ideatum j = .existence c ∧ M.causes c (M.ideatum i)
  b32DivineMatchedOrderYieldsAgreement :
    ∀ i c j, referredToGodAsComplete i → M.ideatum j = .existence c →
      N.ideaConnection j i → M.agreesWith i (M.ideatum i)
  b32AgreementIsSufficientForTruthOnDivineScope :
    ∀ i, referredToGodAsComplete i → M.agreesWith i (M.ideatum i) → M.isTrueIdea i
  b33PositiveErrorWouldHaveActualMode :
    ∀ x i, positiveFormOfError x i → M.Exists x
  b33AdmitPositiveCandidateToCompleteGodScope :
    ∀ g x i, M.God g → M.InGod g x → M.ConceivedThroughGod g x →
      positiveFormOfError x i → referredToGodAsComplete i
  b33ErrorFormDisagreesWithItsObject :
    ∀ x i, positiveFormOfError x i → ¬ M.agreesWith i (M.ideatum i)
  b34AdequateQuaMindBelongsToCompleteScope :
    ∀ h i, N.divineIdeaQuaMind i h → N.AdequateIdea i →
      adequacyInMind i h → referredToGodAsComplete i

/-- The order-to-agreement reasoning has no truth predicate in its
extra premises. In particular it needs no converse of Part I A6. -/
structure DivineAgreementScopeLaws (complete : M.Idea → Prop) : Prop where
  matchedCause :
    ∀ i, complete i → ∃ c j, M.ideatum j = .existence c ∧ M.causes c (M.ideatum i)
  agreementFromOrder :
    ∀ i c j, complete i → M.ideatum j = .existence c →
      N.ideaConnection j i → M.agreesWith i (M.ideatum i)

/-- II.33's supposition about a positive form of error, kept apart
from the conversion of exact agreement into truth in II.32. -/
structure PositiveErrorScopeLaws (complete : M.Idea → Prop)
    (positive : M.Thing → M.Idea → Prop) : Prop where
  actual : ∀ x i, positive x i → M.Exists x
  completeScope : ∀ g x i, M.God g → M.InGod g x → M.ConceivedThroughGod g x →
    positive x i → complete i
  disagrees : ∀ x i, positive x i → ¬ M.agreesWith i (M.ideatum i)

def TruthBridges.agreementScope {N : Vocabulary M} (R : TruthBridges N) :
    DivineAgreementScopeLaws N R.referredToGodAsComplete :=
  ⟨R.b32DivineIdeaHasScopedCausalMatch,R.b32DivineMatchedOrderYieldsAgreement⟩

def TruthBridges.errorScope {N : Vocabulary M} (R : TruthBridges N) :
    PositiveErrorScopeLaws R.referredToGodAsComplete R.positiveFormOfError :=
  ⟨R.b33PositiveErrorWouldHaveActualMode,R.b33AdmitPositiveCandidateToCompleteGodScope,
    R.b33ErrorFormDisagreesWithItsObject⟩

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II32Agreement (complete : S.val.val.Idea → Prop)
    (L : DivineAgreementScopeLaws T.val.val complete) (i : S.val.val.Idea)
    (divine : complete i) : S.val.val.agreesWith i (S.val.val.ideatum i) := by
  obtain ⟨c,j,tag,cause⟩ := L.matchedCause i divine
  have linked := (II07Tagged S T c (S.val.val.ideatum i) j i tag rfl).mp cause
  exact L.agreementFromOrder i c j divine tag linked

theorem II32 (R : TruthBridges T.val.val) (i : S.val.val.Idea)
    (divine : R.referredToGodAsComplete i) : S.val.val.isTrueIdea i :=
  R.b32AgreementIsSufficientForTruthOnDivineScope i divine
    (II32Agreement S T _ R.agreementScope i divine)

/-- The revised II.33 routes through agreement only. This is not a proof
of the printed link through truth in II.32 and A6, though it uses their
agreement content once isolated. -/
theorem II33FromAgreement (complete : S.val.val.Idea → Prop)
    (positive : S.val.val.Thing → S.val.val.Idea → Prop)
    (L : DivineAgreementScopeLaws T.val.val complete)
    (E : PositiveErrorScopeLaws complete positive) :
    ¬ ∃ x i, positive x i := by
  rintro ⟨x,i,p⟩
  obtain ⟨g,hg,_,each,_⟩ := EthicaPartI.Extended.I15 S
  obtain ⟨inside,dependent⟩ := each x (E.actual x i p)
  have full := E.completeScope g x i hg inside dependent p
  exact E.disagrees x i p (II32Agreement S T complete L i full)

theorem II33 (R : TruthBridges T.val.val) :
    ¬ ∃ x i, R.positiveFormOfError x i :=
  II33FromAgreement S T _ _ R.agreementScope R.errorScope

theorem II34 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (R : TruthBridges T.val.val)
    (h : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (i : S.val.val.Idea) (seen : T.val.val.perceivesOccurrenceIdea h i)
    (adequate : T.val.val.AdequateIdea i) (full : R.adequacyInMind i h) :
    S.val.val.isTrueIdea i :=
  II32 S T R i (R.b34AdequateQuaMindBelongsToCompleteScope h i
    (((II11c S T H B P h hum actual).2 i).mpr seen) adequate full)

end Extended

namespace Audit
open EthicaPartI.Audit

def matchingButUnclassified : EthicaPartI :=
  { finiteAndInfinite with isTrueIdea := fun _ => False }

def matchingButUnclassifiedCore : EthicaPartI.CoreModel :=
  ⟨matchingButUnclassified,
    ⟨mixedCore.d1,mixedCore.d2Cross,mixedCore.d3,mixedCore.d5,mixedCore.a1,
      mixedCore.a2,mixedCore.a3,mixedCore.a4,mixedCore.a5,
      fun _ h => False.elim h,mixedCore.a7⟩⟩

/-- A6 has direction True → Agreement. It does not license the
    converse read by II.32. This model satisfies the implemented
    Part I Core; it is not claimed to validate every Part II bridge. -/
theorem A6CannotConvertAgreementToTruth :
    ∃ K : EthicaPartI.CoreModel.{0}, ∃ i : K.val.Idea,
      K.val.agreesWith i (K.val.ideatum i) ∧ ¬ K.val.isTrueIdea i :=
  ⟨matchingButUnclassifiedCore,(),trivial,id⟩

end Audit
end EthicaPartII
#print axioms EthicaPartII.Extended.II32
#print axioms EthicaPartII.Extended.II33
#print axioms EthicaPartII.Extended.II34
#print axioms EthicaPartII.Audit.A6CannotConvertAgreementToTruth

#print axioms EthicaPartII.Extended.II32Agreement
#print axioms EthicaPartII.Extended.II33FromAgreement
