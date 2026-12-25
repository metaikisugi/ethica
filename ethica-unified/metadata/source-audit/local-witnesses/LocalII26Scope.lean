import Ethica.PartII.TaggedExternalScopeModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def taggedII26Presentation : ImaginationVocabulary taggedParts :=
  { taggedImagination with
    presentsAsHere h e i t := taggedImagination.presentsAsHere h e i t ∨
      (h = (3 : Nat) ∧ e = (2 : Nat) ∧ i = (Sum.inl 13 : IdeaCoordinate)) }

theorem taggedII26ParallelismDoesNotIdentifyThePresentedRoute :
    taggedEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    taggedEpisode.primaryIdeaFor (Sum.inl 4 : IdeaCoordinate) (3 : Nat) ∧
    taggedEpisode.Body (2 : Nat) ∧ taggedBase.Exists (2 : Nat) ∧
    (taggedBase.causes (2 : Nat) (.existence (4 : Nat)) ↔
      taggedEpisode.ideaConnection (Sum.inl 2 : IdeaCoordinate) (Sum.inl 4 : IdeaCoordinate)) ∧
    (∀ x, ¬ taggedBase.causes (2 : Nat) (.existence x)) ∧
    ImaginesAt taggedParts taggedII26Presentation (3 : Nat) (2 : Nat) true ∧
    (∀ o, ¬ taggedEpisode.occurrenceRepresentedBy (Sum.inl 13 : IdeaCoordinate) (4 : Nat) o) ∧
    (∀ o t, ¬ taggedII26Presentation.affectAt (4 : Nat) (2 : Nat) o t) ∧
    ¬ (∃ o, taggedMotion.jointlyDeterminesEffect (4 : Nat) (2 : Nat) o) := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,positiveIsBody 2 (by decide),trivial,?_,?_,?_,?_,?_,?_⟩
  · exact Iff.rfl
  · intro x h
    change (2 : Nat) = 0 ∨ (3 ≤ (show Nat from x) ∧
      (2 = (show Nat from x) + 1 ∨ ((show Nat from x) = 4 ∧ 6 ≤ 2 ∧ 2 ≤ 9))) at h
    rcases h with impossible | ⟨base,step | ⟨_,small,_⟩⟩ <;> omega
  · exact ⟨Sum.inl 13,⟨.inr (.inl rfl),rfl⟩,.inr ⟨rfl,rfl,rfl⟩⟩
  · intro _ rc
    exact (by decide : (13 : Nat) ≠ 3) (Sum.inl.inj rc.1)
  · intro o t hist
    have e := hist.1.2
    cases o
    · exact (by decide : (2 : Nat) ≠ 8) e
    · exact (by decide : (2 : Nat) ≠ 9) e
  · rintro ⟨o,_,e⟩
    cases o
    · exact (by decide : (2 : Nat) ≠ 8) e
    · exact (by decide : (2 : Nat) ≠ 9) e

/-- The same model still supports the positive route via an actual
    shared bodily affection, without presenting every idea as such. -/
theorem taggedII26AffectionStillSupportsPresence :
    taggedII26Presentation.affectAt (4 : Nat) (8 : Nat) false false ∧
    taggedEpisode.occurrenceRepresentedBy (Sum.inl 3 : IdeaCoordinate) (4 : Nat) false ∧
    taggedAffection.ideaInvolvesBodyNature (Sum.inl 3 : IdeaCoordinate) (8 : Nat) ∧
    ImaginesAt taggedParts taggedII26Presentation (3 : Nat) (8 : Nat) false := by
  exact ⟨⟨⟨rfl,rfl⟩,.inl rfl⟩,⟨rfl,rfl⟩,
    ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩,
    ⟨Sum.inl 3,⟨.inl rfl,rfl⟩,.inl ⟨rfl,rfl,.inl rfl⟩⟩⟩

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.taggedII26ParallelismDoesNotIdentifyThePresentedRoute
#print axioms EthicaPartII.Audit.taggedII26AffectionStillSupportsPresence
