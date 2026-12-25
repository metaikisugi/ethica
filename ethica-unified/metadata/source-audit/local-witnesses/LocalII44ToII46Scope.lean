import Ethica.PartII.TaggedTruthModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def taggedII44AsNecessary (h : Nat) (i : IdeaCoordinate) : Prop :=
  h = 3 ∧ i = Sum.inr 4

theorem taggedII44TruthAndNecessityDoNotFixPresentation :
    taggedBase.ideatum (Sum.inl 4 : IdeaCoordinate) = .existence (4 : Nat) ∧
    taggedBase.isTrueIdea (Sum.inl 4 : IdeaCoordinate) ∧
    taggedBase.agreesWith (Sum.inl 4 : IdeaCoordinate) (.existence (4 : Nat)) ∧
    (∀ w v, taggedBase.isCase w → taggedBase.isCase v →
      taggedBase.sameDivineOrder w v → (taggedBase.existsIn w (4 : Nat) ↔ taggedBase.existsIn v (4 : Nat))) ∧
    ¬ taggedII44AsNecessary 3 (Sum.inl 4) ∧ taggedII44AsNecessary 3 (Sum.inr 4) := by
  obtain ⟨_,_,fixed⟩ := EthicaPartI.Extended.I29 taggedExtended
  exact ⟨rfl,trivial,trivial,fun w v hw hv ord => (fixed (4 : Nat) trivial w v hw hv ord).1,
    fun a => Sum.noConfusion a.2,⟨rfl,rfl⟩⟩

/-- One and the same idea can carry its finite object's essence and
    existence as content while its representation of the cause lacks
    the attribute under which the cause operates. -/
def taggedII45FiniteEssence (i : IdeaCoordinate) (x : Nat) : Prop := i = Sum.inl x
def taggedII45AttributeConcept (i : IdeaCoordinate) (a : Nat) : Prop := i = Sum.inr 4 ∧ a = 1

theorem taggedII45GeneralCausalKnowledgeDoesNotExposeAttribute :
    taggedBase.God (0 : Nat) ∧ taggedBase.Exists (4 : Nat) ∧
    taggedBase.ideatum (Sum.inl 4 : IdeaCoordinate) = .existence (4 : Nat) ∧
    taggedII45FiniteEssence (Sum.inl 4) 4 ∧
    taggedBase.causes (0 : Nat) (.existence (4 : Nat)) ∧
    taggedEpisode.formalCauseAsAttribute (0 : Nat) (1 : Nat) (.existence (4 : Nat)) ∧
    taggedBase.dependsForKnowledge (.existence (4 : Nat)) (0 : Nat) ∧
    ¬ taggedII45AttributeConcept (Sum.inl 4) 1 ∧ taggedII45AttributeConcept (Sum.inr 4) 1 := by
  have cause : taggedBase.causes (0 : Nat) (.existence (4 : Nat)) := .inl rfl
  exact ⟨mixedGodAt (O := Bool),trivial,rfl,rfl,cause,⟨rfl,rfl⟩,
    (EthicaPartI.Core.A4 taggedExtended.val (0 : Nat) (.existence (4 : Nat)) cause).1,
    fun a => Sum.noConfusion a.1,⟨rfl,rfl⟩⟩

def taggedII46ShowsDivine (i : IdeaCoordinate) (g : Nat) : Prop :=
  g=0 ∧ ∃ x : Nat, i = Sum.inl x
def taggedII46LocalFeature (a x : Nat) : Prop := a=x

theorem taggedII46CommonTargetNeedNotBeCommonExplanatoryFeature :
    taggedParts.bodyPartOf (6 : Nat) (4 : Nat) ∧
    (∀ x : Nat, taggedII46ShowsDivine (Sum.inl x) 0) ∧
    taggedII46LocalFeature 4 4 ∧ taggedII46LocalFeature 6 6 ∧
    ¬ (∃ a, taggedII46LocalFeature a 4 ∧ taggedII46LocalFeature a 6) := by
  exact ⟨⟨rfl,.inr (.inl rfl)⟩,fun x => ⟨rfl,x,rfl⟩,rfl,rfl,
    fun ⟨_,f,g⟩ => (by decide : (4 : Nat) ≠ 6) (f.symm.trans g)⟩

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.taggedII44TruthAndNecessityDoNotFixPresentation
#print axioms EthicaPartII.Audit.taggedII45GeneralCausalKnowledgeDoesNotExposeAttribute
#print axioms EthicaPartII.Audit.taggedII46CommonTargetNeedNotBeCommonExplanatoryFeature
