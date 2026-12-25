import Ethica.PartII.TaggedDurationModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def taggedII29ReflectiveBasis : ExplanationScope taggedEpisode where
  requiredToExplain := taggedIndependentHistory.requiredToExplain
  availableInIdea i c := taggedIndependentHistory.availableInIdea i c ∨
    (i = (Sum.inl 13 : IdeaCoordinate) ∧ (c = (5 : Nat) ∨ c = (15 : Nat)))

theorem taggedII29ReflectionNeedNotInheritOriginalLack :
    taggedBase.A6Text ∧
    taggedEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    taggedEpisode.primaryIdeaFor (Sum.inl 4 : IdeaCoordinate) (3 : Nat) ∧
    taggedMotion.jointlyDeterminesEffect (4 : Nat) (8 : Nat) false ∧
    taggedEpisode.occurrenceRepresentedBy (Sum.inl 3 : IdeaCoordinate) (4 : Nat) false ∧
    taggedBase.ideatum (Sum.inl 13 : IdeaCoordinate) = .existence (taggedEpisode.ideaMode (Sum.inl 3 : IdeaCoordinate)) ∧
    taggedEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 13 : IdeaCoordinate) ∧
    taggedII29ReflectiveBasis.requiredToExplain (4 : Nat) (5 : Nat) ∧
    taggedII29ReflectiveBasis.requiredToExplain (14 : Nat) (5 : Nat) ∧
    ¬ AdequatelyExplains taggedII29ReflectiveBasis (Sum.inl 3 : IdeaCoordinate) (4 : Nat) ∧
    AdequatelyExplains taggedII29ReflectiveBasis (Sum.inl 13 : IdeaCoordinate) (14 : Nat) := by
  refine ⟨EthicaPartI.Core.A6 taggedExtended.val,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,
    ⟨.inr (.inl rfl),rfl⟩,.inl rfl,.inr ⟨rfl,rfl⟩,?_,?_⟩
  · intro all
    rcases all (5 : Nat) (.inl rfl) with (h | bad) | ⟨bad,_⟩
    · exact h.2.1 rfl
    · exact (by decide : (5 : Nat) ≠ 4) bad
    · exact (by decide : (3 : Nat) ≠ 13) (Sum.inl.inj bad)
  · intro c hc
    exact .inr ⟨rfl,hc.elim Or.inr (fun v => Or.inl v.2)⟩

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.taggedII29ReflectionNeedNotInheritOriginalLack
