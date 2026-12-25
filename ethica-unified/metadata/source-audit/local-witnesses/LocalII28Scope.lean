import Ethica.PartII.TaggedDurationModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

/-- Token-level distinction of the observed operation, rather than
    possession of every premise of its causal explanation. -/
def taggedII28OperationClear (i : IdeaCoordinate) : Prop :=
  taggedEpisode.occurrenceRepresentedBy i (4 : Nat) false ∧
  taggedMotion.jointlyDeterminesEffect (4 : Nat) (8 : Nat) false ∧
  ¬ taggedMotion.jointlyDeterminesEffect (4 : Nat) (8 : Nat) true

def taggedII28LocalClarity : ClarityVocabulary taggedIndependentHistory :=
  { taggedClarity with
    clearAndDistinctQuaMind h i := taggedEpisode.divineIdeaQuaMind i h ∧ taggedII28OperationClear i }

theorem taggedII28IncompleteYetDistinctInOccurredAspect :
    taggedParts.bodyPartOf (6 : Nat) (4 : Nat) ∧
    ¬ AdequatelyExplains taggedIndependentHistory (Sum.inl 4 : IdeaCoordinate) (6 : Nat) ∧
    ConsequenceWithoutPremise taggedIndependentHistory taggedII28LocalClarity
      (Sum.inl 3 : IdeaCoordinate) (8 : Nat) ∧
    ConsequenceWithoutPremise taggedIndependentHistory taggedII28LocalClarity
      (Sum.inl 3 : IdeaCoordinate) (6 : Nat) ∧
    taggedII28LocalClarity.clearAndDistinctQuaMind (3 : Nat) (Sum.inl 3 : IdeaCoordinate) := by
  refine ⟨⟨rfl,.inr (.inl rfl)⟩,theSamePartIsRepresentedButNotAdequatelyExplained.2,?_,?_,?_⟩
  · refine ⟨?_,(9 : Nat),.inl rfl,?_⟩
    · trivial
    · rintro (h | h)
      · exact h.2.1 rfl
      · exact (by decide : (9 : Nat) ≠ 4) h
  · refine ⟨?_,(7 : Nat),.inl rfl,?_⟩
    · trivial
    · rintro (h | h)
      · exact h.2.1 rfl
      · exact (by decide : (7 : Nat) ≠ 4) h
  · exact ⟨⟨.inl rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,fun h => (by decide : (8 : Nat) ≠ 9) h.2⟩

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.taggedII28IncompleteYetDistinctInOccurredAspect

namespace EthicaPartII.Audit
open EthicaPartI.Audit
def taggedII28PartPremiseInAffection : ExplanationScope taggedEpisode where
  requiredToExplain := taggedIndependentHistory.requiredToExplain
  availableInIdea i c := taggedIndependentHistory.availableInIdea i c ∨
    (i = (Sum.inl 3 : IdeaCoordinate) ∧ c = (7 : Nat))

theorem taggedII28PrimaryAbsenceNeedNotBeEpisodeAbsence :
    taggedParts.bodyPartOf (6 : Nat) (4 : Nat) ∧
    taggedEpisode.divineIdeaQuaMind (Sum.inl 3 : IdeaCoordinate) (3 : Nat) ∧
    taggedEpisode.occurrenceRepresentedBy (Sum.inl 3 : IdeaCoordinate) (4 : Nat) false ∧
    taggedII28PartPremiseInAffection.requiredToExplain (6 : Nat) (7 : Nat) ∧
    ¬ taggedII28PartPremiseInAffection.availableInIdea (Sum.inl 4 : IdeaCoordinate) (7 : Nat) ∧
    taggedII28PartPremiseInAffection.availableInIdea (Sum.inl 3 : IdeaCoordinate) (7 : Nat) := by
  refine ⟨⟨rfl,.inr (.inl rfl)⟩,⟨.inl rfl,rfl⟩,⟨rfl,rfl⟩,.inl rfl,?_,.inr ⟨rfl,rfl⟩⟩
  rintro ((h | h) | ⟨h,_⟩)
  · exact h.1 rfl
  · exact (by decide : (7 : Nat) ≠ 4) h
  · exact (by decide : (4 : Nat) ≠ 3) (Sum.inl.inj h)

/-- Under complete explanatory clarity, the external half of the proof
    suffices, without identifying primary idea and affection. -/
theorem ii28MissingExternalPremiseExcludesCompleteClarity
    {E : ExplanationScope taggedEpisode} (i : IdeaCoordinate) (e : Nat)
    (C : ClarityVocabulary E) (h : Nat) (nonadequate : ¬ AdequatelyExplains E i e)
    (completeness : C.clearAndDistinctQuaMind h i → AdequatelyExplains E i e) :
    ¬ C.clearAndDistinctQuaMind h i :=
  fun hc => nonadequate (completeness hc)

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.taggedII28PrimaryAbsenceNeedNotBeEpisodeAbsence
#print axioms EthicaPartII.Audit.ii28MissingExternalPremiseExcludesCompleteClarity
