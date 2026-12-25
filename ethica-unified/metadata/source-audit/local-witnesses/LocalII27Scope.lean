import Ethica.PartII.TaggedExternalScopeModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def taggedII27FullOwnHistory : ExplanationScope taggedEpisode where
  requiredToExplain := taggedIndependentHistory.requiredToExplain
  availableInIdea i c := taggedIndependentHistory.availableInIdea i c ∨
    (i = (Sum.inl 3 : IdeaCoordinate) ∧ c = (5 : Nat))

theorem taggedII27VariedAffectionsNeedNotPreventOwnExplanation :
    taggedMotion.jointlyDeterminesEffect (4 : Nat) (8 : Nat) false ∧
    taggedMotion.jointlyDeterminesEffect (4 : Nat) (9 : Nat) true ∧
    ¬ taggedMotion.jointlyDeterminesEffect (4 : Nat) (8 : Nat) true ∧
    taggedEpisode.occurrenceRepresentedBy (Sum.inl 3 : IdeaCoordinate) (4 : Nat) false ∧
    taggedAffection.ideaInvolvesBodyNature (Sum.inl 3 : IdeaCoordinate) (4 : Nat) ∧
    taggedBase.causes (5 : Nat) (.existence (4 : Nat)) ∧
    taggedBase.causes (15 : Nat) (.existence (14 : Nat)) ∧
    AdequatelyExplains taggedII27FullOwnHistory (Sum.inl 3 : IdeaCoordinate) (4 : Nat) := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,fun h => (by decide : (8 : Nat) ≠ 9) h.2,
    ⟨rfl,rfl⟩,⟨rfl,.inr (.inr (.inl rfl))⟩,.inr ⟨by decide,.inl rfl⟩,
    .inr ⟨by decide,.inl rfl⟩,?_⟩
  intro c hc
  change c = (4 : Nat) + 1 ∨ ((4 : Nat) = 14 ∧ c = (5 : Nat)) at hc
  rcases hc with eq | ⟨eq,_⟩
  · exact .inr ⟨rfl,eq⟩
  · exact ((by decide : (4 : Nat) ≠ 14) eq).elim

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.taggedII27VariedAffectionsNeedNotPreventOwnExplanation
