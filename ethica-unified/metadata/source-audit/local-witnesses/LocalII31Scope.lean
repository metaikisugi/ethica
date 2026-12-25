import Ethica.PartII.TaggedDurationModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def taggedII31KnowsExternalOnly : ExplanationScope taggedEpisode where
  requiredToExplain := taggedIndependentHistory.requiredToExplain
  availableInIdea i c := taggedIndependentHistory.availableInIdea i c ∨
    (i = (Sum.inl 3 : IdeaCoordinate) ∧ c = (9 : Nat))

theorem taggedII31SharedCausalLawDoesNotTransferIgnorance :
    taggedEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    taggedEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 3 : IdeaCoordinate) ∧
    taggedDuration.finitePerspectiveOnDuration (Sum.inl 3 : IdeaCoordinate) (4 : Nat) ∧
    taggedDuration.finitePerspectiveOnDuration (Sum.inl 3 : IdeaCoordinate) (8 : Nat) ∧
    taggedEpisode.Duration (4 : Nat) false false ∧ taggedEpisode.Duration (8 : Nat) false false ∧
    (∀ n : Nat, taggedBase.causes (n+5) (.existence (n+4)) ∧
      taggedBase.causes (n+9) (.existence (n+8)) ∧
      taggedBase.determinesThis (n+5) (n+4) false ∧
      taggedBase.determinesThis (n+9) (n+8) false) ∧
    ¬ AdequatelyExplains taggedII31KnowsExternalOnly (Sum.inl 3 : IdeaCoordinate) (4 : Nat) ∧
    AdequatelyExplains taggedII31KnowsExternalOnly (Sum.inl 3 : IdeaCoordinate) (8 : Nat) := by
  refine ⟨⟨rfl,rfl⟩,⟨.inl rfl,rfl⟩,⟨rfl,by decide⟩,⟨rfl,by decide⟩,
    taggedActualDuration 4,taggedActualDuration 8,?_,?_,?_⟩
  · intro n
    exact ⟨.inr ⟨by omega,.inl rfl⟩,.inr ⟨by omega,.inl rfl⟩,
      .inr ⟨by omega,rfl⟩,.inr ⟨by omega,rfl⟩⟩
  · intro all
    rcases all (5 : Nat) (.inl rfl) with (h | eq) | ⟨_,eq⟩
    · exact h.2.1 rfl
    · exact (by decide : (5 : Nat) ≠ 4) eq
    · exact (by decide : (5 : Nat) ≠ 9) eq
  · intro c hc
    change c = (8 : Nat)+1 ∨ ((8 : Nat) = 14 ∧ c = (5 : Nat)) at hc
    exact hc.elim (fun h => .inr ⟨rfl,h⟩) (fun h => ((by decide : (8 : Nat) ≠ 14) h.1).elim)

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.taggedII31SharedCausalLawDoesNotTransferIgnorance
