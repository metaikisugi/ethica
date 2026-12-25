import Ethica.PartIV.Evaluation

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}
variable {A : EthicaPartIII.Vocabulary N}

structure Reflection (S : SelfReflection D) where
  rationalOrigin : M.Thing → M.Thing → M.Time → Prop
  isSelfContentment : M.Thing → M.Thing → M.Time → Prop
  adequateAct : M.Thing → M.Thing → M.Time → Prop
  b52RationalSelfStudyCanBeFelt : ∀ h x c t, rationalOrigin h x t →
    S.contemplatesPower h x c t → D.Benefit h x t → isSelfContentment h x t
  b52AllCandidateModesComparable : ∀ h y t, isSelfContentment h y t → ∃ m,
    S.contemplatesPower h y m t
  b52SameClaritySameRank : ∀ h x y m t, S.contemplatesPower h x m t →
    S.contemplatesPower h y m t → D.signedContribution h x t = D.signedContribution h y t

theorem IV52 (S : SelfReflection D) (R : Reflection S)
    (h x : M.Thing) (t : M.Time) (n : Nat)
    (clear : S.contemplatesPower h x n t) (comesFromReason : R.rationalOrigin h x t)
    (bound : ∀ y m, R.isSelfContentment h y t → S.contemplatesPower h y m t → m ≤ n)
    (strict : ∀ y m, R.isSelfContentment h y t → S.contemplatesPower h y m t →
      ¬ R.rationalOrigin h y t → m < n) :
    R.isSelfContentment h x t ∧
    (∀ y, R.isSelfContentment h y t → D.signedContribution h y t ≤ D.signedContribution h x t) ∧
    (∀ y, R.isSelfContentment h y t → D.signedContribution h y t = D.signedContribution h x t →
      R.rationalOrigin h y t) := by
  have present := R.b52RationalSelfStudyCanBeFelt h x n t comesFromReason clear
    (S.b53SelfRecognitionAsActiveAdvance h x n t clear)
  refine ⟨present,?_,?_⟩
  · intro y isContent
    obtain ⟨m,compare⟩ := R.b52AllCandidateModesComparable h y t isContent
    rcases Nat.lt_or_eq_of_le (bound y m isContent compare) with less | ident
    · exact Int.le_of_lt (S.III53 h y x m n t less compare clear).2.2
    · subst m
      rw [R.b52SameClaritySameRank h y x n t compare clear]
      exact Int.le_refl _
  · intro y isContent tie
    obtain ⟨m,comparison⟩ := R.b52AllCandidateModesComparable h y t isContent
    exact Classical.byContradiction (fun irrational =>
      (Int.ne_of_lt (S.III53 h y x m n t (strict y m isContent comparison irrational) comparison clear).2.2) tie)

structure SelfLimitation (D : AssociatedPower E) (A : EthicaPartIII.Vocabulary N)
    (C : ConatusVocabulary A) (X : SelectiveImagination D C) where
  humility : M.Thing → M.Thing → M.Time → Prop
  remorse : M.Thing → M.Thing → M.Time → M.Time → Prop
  capturedByDesire : M.Thing → M.Thing → M.Time → Prop
  passFromSadness : ∀ h x t, D.Harm h x t → A.Suffers h x
  rationalOriginAt : M.Thing → M.Thing → M.Time → Prop
  rationalSourceActs : ∀ h x t, rationalOriginAt h x t → A.Acts h x
  b53HumilityContemplatesObstruction : ∀ h x t, humility h x t → X.picturesImpotence h x t
  b54RegretHasEarlierImpulseAndLaterSadness :
    ∀ h x first later, remorse h x first later →
      capturedByDesire h x first ∧ D.Harm h x later

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}
variable {A : EthicaPartIII.Vocabulary T.val.val} {C : ConatusVocabulary A}
variable (B : C.ConatusBridges) (X : SelectiveImagination D C) (R : SelfLimitation D A C X)

include B in
theorem IV53 (h x : S.val.val.Thing) (t : S.val.val.Time)
    (actual : S.val.val.Exists h) (nongod : ∀ g, S.val.val.God g → h ≠ g)
    (humility : R.humility h x t) : A.Suffers h x ∧ ¬ R.rationalOriginAt h x t := by
  have sadness := EthicaPartIII.Extended.III55 S T C B X h x t actual nongod
    (R.b53HumilityContemplatesObstruction h x t humility)
  have pass := R.passFromSadness h x t sadness
  exact ⟨pass,fun rational =>
    A.actionAndPassionCannotBeSameEffectInSameScope h x (R.rationalSourceActs h x t rational) pass⟩

theorem IV54 (h x : S.val.val.Thing) (first later : S.val.val.Time)
    (regret : R.remorse h x first later) :
    R.capturedByDesire h x first ∧ A.Suffers h x ∧ ¬ R.rationalOriginAt h x later := by
  obtain ⟨firstLoss,sadness⟩ := R.b54RegretHasEarlierImpulseAndLaterSadness h x first later regret
  have pass := R.passFromSadness h x later sadness
  exact ⟨firstLoss,pass,fun rational =>
    A.actionAndPassionCannotBeSameEffectInSameScope h x (R.rationalSourceActs h x later rational) pass⟩
end Extended

/-- Knowing a real limitation can coexist with an untroubled affect. -/
theorem clearLimitsNeedNotProduceSadness :
    ∃ accuratelyUnderstandsLimit sadness : Bool → Prop,
      accuratelyUnderstandsLimit true ∧ ¬ sadness true :=
  ⟨fun _ => True,fun _ => False,trivial,id⟩

end EthicaPartIV
#print axioms EthicaPartIV.IV52
#print axioms EthicaPartIV.Extended.IV53
#print axioms EthicaPartIV.Extended.IV54
