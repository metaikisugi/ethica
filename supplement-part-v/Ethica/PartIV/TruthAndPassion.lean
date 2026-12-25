import Ethica.PartIV.Core

namespace EthicaPartIV
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable (A : EthicaPartIII.Vocabulary N)

structure IdeaPersistenceBridges (R : TruthBridges N) (E : ErrorVocabulary N R)
    (C : EthicaPartIII.ConatusVocabulary A) where
  positiveBearer : M.Idea → M.Thing
  suppressedByTruthAlone : M.Thing → M.Idea → Prop
  b01PositiveAspectHasDivineReading :
    ∀ i h, IncompleteJudgment N E i h → R.referredToGodAsComplete i
  b01TruthAloneWouldSuppressItsOwnBearer :
    ∀ i h, M.isTrueIdea i → IncompleteJudgment N E i h → suppressedByTruthAlone h i →
      M.Exists (positiveBearer i) ∧ C.destroys (positiveBearer i) (positiveBearer i) ∧
        C.remainsWithin (positiveBearer i) (positiveBearer i)

structure PartialityBridges where
  partOfNature : M.Thing → Prop
  dependsOnOtherForThisEffect : M.Thing → M.Thing → Prop
  b02PartialCausationRequiresOtherNature :
    ∀ h x, N.human h → A.causallyContributes h x → ¬ A.clearFromCauseAlone h x →
      partOfNature h ∧ dependsOnOtherForThisEffect h x

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable (A : EthicaPartIII.Vocabulary T.val.val)
variable (C : EthicaPartIII.ConatusVocabulary A) (B : C.ConatusBridges)

include B in
theorem IV01 (R : TruthBridges T.val.val) (E : ErrorVocabulary T.val.val R)
    (X : ErrorBridges T.val.val E) (P : IdeaPersistenceBridges A R E C)
    (i : S.val.val.Idea) (h : S.val.val.Thing) (bad : E.judgmentFalseIn i h) :
    ¬ P.suppressedByTruthAlone h i := by
  intro erased
  have incomplete := EthicaPartII.Extended.II35 S T R E X i h bad
  have truth := EthicaPartII.Extended.II32 S T R i (P.b01PositiveAspectHasDivineReading i h incomplete)
  obtain ⟨actual,kill,within⟩ := P.b01TruthAloneWouldSuppressItsOwnBearer i h truth incomplete erased
  exact EthicaPartIII.Extended.III04 S T C B (P.positiveBearer i) (P.positiveBearer i) actual kill within

theorem IV02 (P : PartialityBridges A) (h x : S.val.val.Thing)
    (human : T.val.val.human h) (passive : A.Suffers h x) :
    P.partOfNature h ∧ P.dependsOnOtherForThisEffect h x :=
  P.b02PartialCausationRequiresOtherNature h x human passive.2.1 passive.2.2
end Extended

theorem correctingAJudgmentCanLeaveItsAppearance :
    ∃ apparent erroneous : Bool → Prop, apparent false ∧ apparent true ∧ erroneous false ∧ ¬ erroneous true :=
  ⟨fun _ => True,fun state => state = false,trivial,trivial,rfl,Bool.noConfusion⟩
end EthicaPartIV
#print axioms EthicaPartIV.Extended.IV01
#print axioms EthicaPartIV.Extended.IV02
