import Ethica.PartII.TaggedExternalScopeModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def taggedII25PermitsIndependentHistory : ExplanationScope taggedEpisode where
  requiredToExplain := taggedIndependentHistory.requiredToExplain
  availableInIdea i c := taggedIndependentHistory.availableInIdea i c ∨
    (i = (Sum.inl 3 : IdeaCoordinate) ∧ c = (9 : Nat))

theorem taggedII25InteractionNeedNotExcludeExternalExplanation :
    taggedMotion.jointlyDeterminesEffect (4 : Nat) (8 : Nat) false ∧
    taggedEpisode.occurrenceRepresentedBy (Sum.inl 3 : IdeaCoordinate) (4 : Nat) false ∧
    taggedAffection.ideaInvolvesBodyNature (Sum.inl 3 : IdeaCoordinate) (8 : Nat) ∧
    taggedBase.causes (9 : Nat) (.existence (8 : Nat)) ∧
    taggedBase.causes (19 : Nat) (.existence (18 : Nat)) ∧
    taggedII25PermitsIndependentHistory.requiredToExplain (8 : Nat) (9 : Nat) ∧
    AdequatelyExplains taggedII25PermitsIndependentHistory (Sum.inl 3 : IdeaCoordinate) (8 : Nat) := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩,
    .inr ⟨by decide,.inl rfl⟩,.inr ⟨by decide,.inl rfl⟩,.inl rfl,?_⟩
  intro c hc
  change c = (8 : Nat) + 1 ∨ ((8 : Nat) = 14 ∧ c = (5 : Nat)) at hc
  rcases hc with eq | ⟨eq,_⟩
  · exact .inr ⟨rfl,eq⟩
  · exact ((by decide : (8 : Nat) ≠ 14) eq).elim

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.taggedII25InteractionNeedNotExcludeExternalExplanation
