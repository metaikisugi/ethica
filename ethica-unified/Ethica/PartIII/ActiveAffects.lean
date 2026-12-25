import Ethica.PartIII.ReflectionAffects
import Ethica.PartIII.Agency

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}

structure IndividualAffectScale (M : EthicaPartI) where
  essenceCoordinate : M.Thing → Int
  observedCoordinate : AssociatedPower.Kind → M.Thing → M.Time → Int
  fixedConditionOffset : AssociatedPower.Kind → M.Time → Int
  commonChange : ∀ k h t, observedCoordinate k h t = essenceCoordinate h + fixedConditionOffset k t

theorem III57 (A : IndividualAffectScale M) (k : AssociatedPower.Kind)
    (h g : M.Thing) (t : M.Time) :
    Int.natAbs (A.observedCoordinate k h t - A.observedCoordinate k g t) =
      Int.natAbs (A.essenceCoordinate h - A.essenceCoordinate g) := by
  rw [A.commonChange k h t,A.commonChange k g t]
  congr 1
  omega

theorem distinctEssencesCanAgreeInOneMeasuredAffect :
    ∃ ess response : Bool → Int, ess false ≠ ess true ∧ response false = response true :=
  ⟨fun b => if b then 1 else 0,fun _ => 0,by decide,rfl⟩

variable {A : Vocabulary N}
structure ActiveAffectBridges (D : AssociatedPower E)
    (U : AgencyBridges N A) (C : ConatusVocabulary A) where
  expressesJoyOfUnderstanding : M.Thing → M.Idea → M.Thing → M.Time → Prop
  expressesDesireOfUnderstanding : M.Thing → M.Idea → M.Thing → M.Time → Prop
  b58AdequateEffectCanBeFeltAsJoy :
    ∀ h i x t, N.AdequateIdea i → U.causedThroughIdea h i x → A.Acts h x →
      ∃ y, A.Acts h y ∧ expressesJoyOfUnderstanding h i y t ∧ D.Benefit h y t
  b58ConativeAdequateEffectCanBeDesire :
    ∀ h i x t, C.tendsToPersist h → N.AdequateIdea i → U.causedThroughIdea h i x → A.Acts h x →
      ∃ y, A.Acts h y ∧ expressesDesireOfUnderstanding h i y t ∧ E.Desire h y t
  b59SadnessReducesCapacityAsPassion :
    ∀ h x t, D.Harm h x t → A.Suffers h x

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}
variable (A : Vocabulary T.val.val) (U : AgencyBridges T.val.val A) (C : ConatusVocabulary A)
variable (B : C.ConatusBridges) (X : ActiveAffectBridges D U C)

include B in
theorem III58 (H : HumanEssenceBridges T.val.val) (P : MindConstitutionBridges T.val.val)
    (Z : MindPartBridges T.val.val) (h : S.val.val.Thing) (t : S.val.val.Time)
    (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (nongod : ∀ g, S.val.val.God g → h ≠ g) (i : S.val.val.Idea)
    (seen : T.val.val.perceivesOccurrenceIdea h i) (adequate : T.val.val.AdequateIdea i) :
    (∃ y, A.Acts h y ∧ X.expressesJoyOfUnderstanding h i y t ∧ D.Benefit h y t) ∧
    (∃ z, A.Acts h z ∧ X.expressesDesireOfUnderstanding h i z t ∧ E.Desire h z t) := by
  obtain ⟨⟨x,cause⟩,classifies⟩ := III01 S T A U H P Z h hum actual i seen
  have active := (classifies x cause).1 adequate
  have joy := X.b58AdequateEffectCanBeFeltAsJoy h i x t adequate cause active
  have desire := X.b58ConativeAdequateEffectCanBeDesire h i x t (III06 S T C B h actual nongod) adequate cause active
  exact ⟨joy,desire⟩

include X in
theorem III59 (h x : S.val.val.Thing) (t : S.val.val.Time)
    (k : AssociatedPower.Kind) (classified : D.HasKind k h x t) (active : A.Acts h x) :
    k = .joy ∨ k = .desire := by
  cases k with
  | joy => exact Or.inl rfl
  | desire => exact Or.inr rfl
  | sadness => exact False.elim (A.actionAndPassionCannotBeSameEffectInSameScope h x active
      (X.b59SadnessReducesCapacityAsPassion h x t classified))
end Extended
end EthicaPartIII
#print axioms EthicaPartIII.III57
#print axioms EthicaPartIII.Extended.III58
#print axioms EthicaPartIII.Extended.III59
