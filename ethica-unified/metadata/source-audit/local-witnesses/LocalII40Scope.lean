import Ethica.PartII.TaggedExternalScopeModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def ii40Observed (h : Nat) (i : IdeaCoordinate) : Prop :=
  taggedEpisode.perceivesOccurrenceIdea h i ∨ (h=3 ∧ i=Sum.inl 4)
def ii40DivineQua (i : IdeaCoordinate) (h : Nat) := ii40Observed h i

theorem taggedII40SameMindCausalLinkNeedNotPreserveMarks :
    (∀ h i, ii40Observed h i ↔ ii40DivineQua i h) ∧
    ii40Observed 3 (Sum.inl 4) ∧ ii40Observed 3 (Sum.inl 3) ∧
    taggedBase.causes (14 : Nat) (.existence (13 : Nat)) ∧
    taggedEpisode.AdequateIdea (Sum.inl 4 : IdeaCoordinate) ∧
    ¬ taggedEpisode.AdequateIdea (Sum.inl 3 : IdeaCoordinate) := by
  refine ⟨fun _ _ => Iff.rfl,.inr ⟨rfl,rfl⟩,.inl ⟨.inl rfl,rfl⟩,
    .inr ⟨by decide,.inl rfl⟩,?_,?_⟩
  · intro _ _
    exact .inl (fun z => (by decide : (4 : Nat) ≠ 3) (Sum.inl.inj z))
  · intro all
    exact ((all (Sum.inr 99) trivial).elim (fun h => h rfl) (fun h => h rfl))

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.taggedII40SameMindCausalLinkNeedNotPreserveMarks
