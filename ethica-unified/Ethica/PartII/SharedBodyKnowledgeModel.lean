import Ethica.PartII.SharedRecallModel
import Ethica.PartII.II19

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def episodeBodyEvidence (h b i : Nat) : Prop := h = 3 ∧ b = 4 ∧ i = 3

def episodeBodyKnowledge : BodyKnowledge episodeBodyParts episodeAffection episodeImagination where
  knowsPresentOwnBody h b := ∃ i : Nat, episodeBodyEvidence h b i
  directBodyKnowledge h b := ∃ i : Nat, episodeII.primaryIdeaFor i h ∧
    perceptionBase.ideatum i = .existence b ∧ episodeII.perceivesOccurrenceIdea h i
  bodilyAffectionEvidence := episodeBodyEvidence
  b19RenewingBodyProvidesLinkedRepresentation := by
    intro b p _ h
    have hb : b = (4 : Nat) := h.1
    have choices : p = (8 : Nat) ∨ p = (9 : Nat) := h.2
    subst b
    rcases choices with hp | hp
    · subst p; exact ⟨.inr ⟨by decide,.inr ⟨rfl,by decide,by decide⟩⟩,(8 : Nat),rfl⟩
    · subst p; exact ⟨.inr ⟨by decide,.inr ⟨rfl,by decide,by decide⟩⟩,(9 : Nat),rfl⟩
  b19RenewalScopeNotMindAlone := by
    intro h b j p i primary ri renewal rj edge divine
    exact divine.1.elim
      (fun e => (by decide : (4 : Nat) ≠ 3) (primary.1.symm.trans e))
      (fun e => (by decide : (4 : Nat) ≠ 13) (primary.1.symm.trans e))
  b19DirectKnowledgeRequiresConstitutivePercept := by
    intro h b j primary rj direct
    obtain ⟨i,hi,_,perceived⟩ := direct
    have e : i = j := hi.1.trans primary.1.symm
    exact e ▸ perceived
  b19ChannelsExhaustOwnBodyKnowledge := fun _ _ _ _ known => .inr known
  b19PerceivedAffectionRevealsPresentOwnBody := by
    intro h b e o i t direct _ represented perceived _
    exact ⟨⟨direct.1,direct.2,represented.1⟩,i,direct.1,direct.2,represented.1⟩

theorem actualOwnBodyKnowledgeIsMediated :
    episodeBodyKnowledge.knowsPresentOwnBody (3 : Nat) (4 : Nat) ∧
    ¬ episodeBodyKnowledge.directBodyKnowledge (3 : Nat) (4 : Nat) ∧
    ∃ i, episodeBodyKnowledge.bodilyAffectionEvidence (3 : Nat) (4 : Nat) i := by
  obtain ⟨b,_,direct,noDirect,via⟩ :=
    Extended.II19 perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
      episodeIIMindConstitution oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges
      oneMindBodyBridges episodeMotion episodeBodyParts episodeSixBodyPostulates episodeAffection
      episodeImagination episodeBodyKnowledge (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have hb : b = (4 : Nat) := direct.2
  subst b
  obtain ⟨i,evidence,known⟩ :=
    Extended.II19ViaAffection perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
      episodeIIMindConstitution oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges
      episodeMotion episodeBodyParts episodeInteraction episodeAffection episodeImagination
      episodeBodyKnowledge (3 : Nat) (0 : Nat) (4 : Nat) (8 : Nat) rfl trivial (mixedGodAt (O := Bool))
      ⟨rfl,rfl⟩ (positiveIsBody 4 (by decide)) (positiveIsBody 8 (by decide))
      (4 : Nat) ⟨rfl,rfl⟩ rfl finiteFour false false ⟨⟨rfl,rfl⟩,.inl rfl⟩ ⟨rfl,rfl⟩
  exact ⟨known,noDirect,⟨i,evidence⟩⟩

theorem renewalCauseIsNotOperativePredecessor :
    perceptionBase.causes (8 : Nat) (.existence (4 : Nat)) ∧
    ¬ perceptionBase.determinesThis (8 : Nat) (4 : Nat) false :=
  ⟨.inr ⟨by decide,.inr ⟨rfl,by decide,by decide⟩⟩,
    fun h => h.elim (by decide : (8 : Nat) ≠ 0) (fun h => (by decide : (8 : Nat) ≠ 5) h.2)⟩

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.actualOwnBodyKnowledgeIsMediated
#print axioms EthicaPartII.Audit.renewalCauseIsNotOperativePredecessor
