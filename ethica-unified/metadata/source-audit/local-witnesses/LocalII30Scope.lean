import Ethica.PartII.TaggedDurationModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def taggedII30KnownDurationFactor : ExplanationScope taggedEpisode where
  requiredToExplain := taggedIndependentHistory.requiredToExplain
  availableInIdea i c := taggedIndependentHistory.availableInIdea i c ∨
    (i = (Sum.inl 3 : IdeaCoordinate) ∧ c = (5 : Nat))

theorem taggedII30InfiniteOrderDoesNotForceIncompleteDuration :
    taggedEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    taggedEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 3 : IdeaCoordinate) ∧
    taggedEpisode.Duration (4 : Nat) false false ∧
    ¬ taggedEpisode.intrinsicNatureFixesDurationEnd (4 : Nat) ∧
    (∀ c, ¬ taggedEpisode.causesExistenceAlsoFixesDurationEnd c (4 : Nat)) ∧
    taggedDuration.finitePerspectiveOnDuration (Sum.inl 3 : IdeaCoordinate) (4 : Nat) ∧
    taggedDuration.relatesToDurationEnd (5 : Nat) (4 : Nat) ∧
    (∃ s : Nat → taggedBase.FiniteOperativeState false, (s 0).val.1 = (4 : Nat) ∧
      ∀ n, (s (n+1)).val.1 ≠ (s n).val.1 ∧
        taggedBase.causes (s (n+1)).val.1 (.existence (s n).val.1) ∧
        taggedBase.determinesThis (s (n+1)).val.1 (s n).val.1 (s n).val.2) ∧
    AdequatelyExplains taggedII30KnownDurationFactor (Sum.inl 3 : IdeaCoordinate) (4 : Nat) := by
  refine ⟨⟨rfl,rfl⟩,⟨.inl rfl,rfl⟩,taggedActualDuration 4,id,fun _ => id,⟨rfl,by decide⟩,rfl,?_,?_⟩
  · let s : Nat → taggedBase.FiniteOperativeState false :=
      fun n => ⟨(n+4,false),taggedFinite _ (by omega),trivial⟩
    refine ⟨s,rfl,fun n => ⟨?_,?_,?_⟩⟩
    · change n+1+4 ≠ n+4
      omega
    · exact .inr ⟨by change 3 ≤ n+4; omega,.inl (by change n+1+4 = n+4+1; omega)⟩
    · exact .inr ⟨by change 3 ≤ n+4; omega,by change n+1+4 = n+4+1; omega⟩
  · intro c hc
    change c = (4 : Nat) + 1 ∨ ((4 : Nat) = 14 ∧ c = (5 : Nat)) at hc
    exact hc.elim (fun v => .inr ⟨rfl,v⟩) (fun v => ((by decide : (4 : Nat) ≠ 14) v.1).elim)

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.taggedII30InfiniteOrderDoesNotForceIncompleteDuration
