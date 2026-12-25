import Ethica.PartII.TaggedCompositionModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

/-- Hold the factors of explanation fixed, but permit the primary idea
    to make the independently prior cause of part 6 available. -/
def taggedII24PermitsIndependentHistory : ExplanationScope taggedEpisode where
  requiredToExplain := taggedIndependentHistory.requiredToExplain
  availableInIdea i c := taggedIndependentHistory.availableInIdea i c ∨
    (i = (Sum.inl 4 : IdeaCoordinate) ∧ c = (7 : Nat))

theorem taggedII24ExternalPredecessorDoesNotForceItsUnavailability :
    (∃ (subpart : taggedBase.Thing) (old new : BodyOrganization taggedBase Bool) (r : Bool),
      taggedComponentHistory.nestedPartOf subpart (6 : Nat) ∧
      old.occupant r = subpart ∧ new.occupant r ≠ subpart ∧ Organization.SameForm old new) ∧
    taggedParts.bodyPartOf (6 : Nat) (4 : Nat) ∧
    taggedBase.causes (7 : Nat) (.existence (6 : Nat)) ∧
    taggedBase.causes (17 : Nat) (.existence (16 : Nat)) ∧
    (Sum.inl 4 : IdeaCoordinate) ≠ Sum.inl 7 ∧
    taggedII24PermitsIndependentHistory.requiredToExplain (6 : Nat) (7 : Nat) ∧
    AdequatelyExplains taggedII24PermitsIndependentHistory (Sum.inl 4 : IdeaCoordinate) (6 : Nat) := by
  have part : taggedParts.bodyPartOf (6 : Nat) (4 : Nat) := ⟨rfl,.inr (.inl rfl)⟩
  obtain ⟨subpart,old,new,r,nested,former,departed,kinds,union⟩ :=
    taggedComponentHistory.b24NestedPartCanLeaveWithoutChangeOfComponentForm
      (4 : Nat) (6 : Nat) taggedBody part
  refine ⟨⟨subpart,old,new,r,nested,former,departed,
    Organization.lemma4RolePreservingReplacement _ _ _ ⟨kinds,union⟩⟩,
    part,?_,?_,?_,.inl rfl,?_⟩
  · exact .inr ⟨by decide,.inl rfl⟩
  · exact .inr ⟨by decide,.inl rfl⟩
  · intro h
    have he := Sum.inl.inj h
    exact (by decide : (4 : Nat) ≠ 7) he
  · intro c hc
    change c = (6 : Nat) + 1 ∨ ((6 : Nat) = 14 ∧ c = (5 : Nat)) at hc
    rcases hc with eq | ⟨eq,_⟩
    · exact .inr ⟨rfl,eq⟩
    · exact ((by decide : (6 : Nat) ≠ 14) eq).elim

theorem taggedII24RepresentationWithIndependentHistoryExcluded :
    ¬ AdequatelyExplains taggedIndependentHistory (Sum.inl 4 : IdeaCoordinate) (6 : Nat) :=
  theSamePartIsRepresentedButNotAdequatelyExplained.2

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.taggedII24ExternalPredecessorDoesNotForceItsUnavailability
#print axioms EthicaPartII.Audit.taggedII24RepresentationWithIndependentHistoryExcluded
