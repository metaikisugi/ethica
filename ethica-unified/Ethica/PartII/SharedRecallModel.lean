import Ethica.PartII.SharedAffectionModel
import Ethica.PartII.II17II18

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def episodeImaginationWithCue (enabled : Bool) : ImaginationVocabulary episodeBodyParts where
  affectAt b e o t := episodeMotion.jointlyDeterminesEffect b e o ∧ (t = false ∨ enabled = true)
  blocksPresence _ _ _ := False
  presentsAsHere h e i t := h = (3 : Nat) ∧ i = (3 : Nat) ∧
    (e = (8 : Nat) ∨ e = (9 : Nat)) ∧ (t = false ∨ enabled = true)
  returnedFromTrace b e t := b = (4 : Nat) ∧ e = (8 : Nat) ∧ t = true ∧ enabled = true
  remembersAt h e t := h = (3 : Nat) ∧ e = (9 : Nat) ∧ t = true ∧ enabled = true

abbrev episodeImagination := episodeImaginationWithCue true

private theorem twoEpisodeSources (b e : Nat) (o : Bool)
    (aff : episodeMotion.jointlyDeterminesEffect b e o) : e = 8 ∨ e = 9 := by
  cases o
  · exact .inl aff.2
  · exact .inr aff.2

theorem episodeImaginationLawsAt (enabled : Bool) :
    ImaginationBridges episodeBodyParts (episodeImaginationWithCue enabled) episodeAffection where
  b17OccurringAffectionUsesJointNature := fun _ _ _ _ h => h.1
  b17UnblockedInvolvingPerceptPresentsAsHere := by
    intro h b e o i t bd aff unblocked perc repr involved
    exact ⟨bd.1,repr.1,twoEpisodeSources _ _ _ aff.1,aff.2⟩
  b17RepeatedSurfaceReplayRestoresTheSameKindOfAffection := by
    intro b p q e o₁ o₂ t _ _ replay _ _ _ _
    exact ⟨false,⟨replay.1,replay.2.1⟩,.inr replay.2.2.2⟩

private theorem otherSource (enabled : Bool) (b e d : Nat)
    (joint : LearnedTogether episodeBodyParts (episodeImaginationWithCue enabled) b e d)
    (diff : e ≠ d) (he : e = 8) : d = 9 := by
  obtain ⟨t,_,p,_,hd⟩ := joint
  exact (twoEpisodeSources b d p hd.1).resolve_left (fun z => diff (he.trans z.symm))

theorem episodeAssociationAt (enabled : Bool) :
    AssociationBridges episodeBodyParts (episodeImaginationWithCue enabled) where
  b18ReplayOfOneCuesOtherDisposition := by
    intro b e d t together diff replay
    exact ⟨true,⟨replay.1,otherSource enabled _ _ _ together diff replay.2.1⟩,.inr replay.2.2.2⟩
  b18AssociatedPresentationIsRecall := by
    intro h b e d t bd together diff replay _
    exact ⟨bd.1,otherSource enabled _ _ _ together diff replay.2.1,replay.2.2⟩

theorem positiveIsBody (x : Nat) (nz : x ≠ 0) : episodeII.Body x :=
  ⟨⟨(0 : Nat),⟨rfl,rfl⟩,nz,rfl⟩,(0 : Nat),(1 : Nat),mixedGodAt (O := Bool),rfl,rfl,⟨nz,rfl⟩,⟨nz,rfl⟩⟩

theorem finiteFour : perceptionBase.FiniteDeterminate (4 : Nat) :=
  ⟨trivial,(by decide : 3 ≤ (4 : Nat)),(),(5 : Nat),(by decide : (5 : Nat) ≠ 4),
    ⟨(by decide : 3 ≤ (4 : Nat)),(by decide : 3 ≤ (5 : Nat))⟩,(by decide : 3 ≤ (4 : Nat)),rfl⟩

private theorem earlierTogether :
    LearnedTogether episodeBodyParts episodeImagination (4 : Nat) (8 : Nat) (9 : Nat) :=
  ⟨false,false,true,⟨⟨rfl,rfl⟩,.inl rfl⟩,⟨⟨rfl,rfl⟩,.inl rfl⟩⟩

private theorem eightAbsent :
    ¬ perceptionBase.existsAtTime perceptionBase.actualCase true (8 : Nat) :=
  fun z => z.elim (by decide : ¬ (8 : Nat) < 3) Bool.noConfusion

theorem presentedInAbsenceAfterTrace :
    (¬ perceptionBase.existsAtTime perceptionBase.actualCase true (8 : Nat)) ∧
      ImaginesAt episodeBodyParts episodeImagination (3 : Nat) (8 : Nat) true := by
  have hit : episodeMotion.impactAgainstImmovableBody (5 : Nat) (6 : Nat) true :=
    ⟨.inr ⟨rfl,rfl⟩,rfl⟩
  exact Extended.II17cTrace perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
    episodeIIMindConstitution oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges
    episodeMotion episodeBodyParts episodeInteraction episodeAffection episodeImagination
    (episodeImaginationLawsAt true) episodeSixBodyPostulates
    (3 : Nat) (0 : Nat) (4 : Nat) (8 : Nat) (5 : Nat) (6 : Nat) rfl trivial
    (mixedGodAt (O := Bool)) (positiveIsBody 4 (by decide)) (positiveIsBody 8 (by decide))
    (by decide : (8 : Nat) ≠ 4) ⟨rfl,rfl⟩ (4 : Nat) ⟨rfl,rfl⟩ rfl finiteFour
    ⟨rfl,.inl rfl⟩ ⟨rfl,.inr (.inl rfl)⟩ rfl rfl ⟨rfl,rfl,rfl⟩
    true true true hit hit ⟨rfl,rfl,rfl,rfl⟩ id eightAbsent

theorem rememberedOtherWhenFirstTraceReplays :
    episodeImagination.remembersAt (3 : Nat) (9 : Nat) true :=
  Extended.II18 perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
    episodeIIMindConstitution oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges
    episodeMotion episodeBodyParts episodeInteraction episodeAffection episodeImagination
    (episodeImaginationLawsAt true) (episodeAssociationAt true)
    (3 : Nat) (0 : Nat) (4 : Nat) (8 : Nat) (9 : Nat) rfl trivial (mixedGodAt (O := Bool))
    (positiveIsBody 4 (by decide)) (positiveIsBody 9 (by decide)) ⟨rfl,rfl⟩
    (4 : Nat) ⟨rfl,rfl⟩ rfl finiteFour true earlierTogether (by decide : (8 : Nat) ≠ 9)
    ⟨rfl,rfl,rfl,rfl⟩ id

/-- The switch illustrates the missing explanatory bridge. It does
    not establish the association law from mere co-occurrence. -/
theorem priorCoOccurrenceWithoutCueGivesNoLaterRecall :
    LearnedTogether episodeBodyParts (episodeImaginationWithCue false)
      (4 : Nat) (8 : Nat) (9 : Nat) ∧
      ¬ ImaginesAt episodeBodyParts (episodeImaginationWithCue false) (3 : Nat) (9 : Nat) true ∧
      ¬ (episodeImaginationWithCue false).remembersAt (3 : Nat) (9 : Nat) true := by
  refine ⟨⟨false,false,true,⟨⟨rfl,rfl⟩,.inl rfl⟩,⟨⟨rfl,rfl⟩,.inl rfl⟩⟩,?_,?_⟩
  · rintro ⟨i,_,p⟩
    exact p.2.2.2.elim Bool.noConfusion Bool.noConfusion
  · intro r
    exact Bool.noConfusion r.2.2.2

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.presentedInAbsenceAfterTrace
#print axioms EthicaPartII.Audit.rememberedOtherWhenFirstTraceReplays
#print axioms EthicaPartII.Audit.priorCoOccurrenceWithoutCueGivesNoLaterRecall
