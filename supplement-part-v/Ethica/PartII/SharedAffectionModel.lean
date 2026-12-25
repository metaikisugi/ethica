import Ethica.PartII.SharedBodyPostulateModel
import Ethica.PartII.II16

namespace EthicaPartII.Audit

open EthicaPartI.Audit

/-- The two external causes of the two affections remain distinct even
    though this example uses one perceiving idea token for both. -/
def episodeAffection : AffectionContent episodeMotion where
  ideaInvolvesBodyNature i c := i = (3 : Nat) ∧
    (c = (0 : Nat) ∨ c = (5 : Nat) ∨ c = (4 : Nat) ∨ c = (8 : Nat) ∨ c = (9 : Nat))
  b16ParticipantIsKnowledgeRelevantCause := by
    intro x y c o joint either _
    have hx : x = (4 : Nat) := joint.1
    have hy : y = (8 : Nat) ∨ y = (9 : Nat) := by
      change Bool at o
      cases o
      · exact .inl joint.2
      · exact .inr joint.2
    exact .inr (.inr ⟨hx,either.elim (fun e => .inl (e.trans hx)) (fun e => .inr (e.symm ▸ hy))⟩)
  b16KnowledgeDependenceYieldsContent := by
    intro x c o i ri depends _
    have hx : x = (4 : Nat) := ri.2
    subst x
    rcases depends with z | ⟨_,five⟩ | ⟨_,participants⟩
    · exact ⟨ri.1,.inl z⟩
    · exact ⟨ri.1,.inr (.inl five)⟩
    · exact ⟨ri.1,.inr (.inr participants)⟩
  b16AffectionMakesBodilyOccurrence := fun _ _ _ _ _ joint => joint.1

private theorem modelBody (x : Nat) (nz : x ≠ 0) : episodeII.Body x :=
  ⟨⟨(0 : Nat),⟨rfl,rfl⟩,nz,rfl⟩,(0 : Nat),(1 : Nat),mixedGodAt (O := Bool),rfl,rfl,⟨nz,rfl⟩,⟨nz,rfl⟩⟩

theorem bothExternalBodiesInvolvedInPerception :
    ∃ i j,
      episodeII.perceivesOccurrenceIdea (3 : Nat) i ∧ episodeII.perceivesOccurrenceIdea (3 : Nat) j ∧
      episodeII.occurrenceRepresentedBy i (4 : Nat) false ∧
      episodeII.occurrenceRepresentedBy j (4 : Nat) true ∧
      episodeAffection.ideaInvolvesBodyNature i (4 : Nat) ∧
      episodeAffection.ideaInvolvesBodyNature i (8 : Nat) ∧
      episodeAffection.ideaInvolvesBodyNature j (4 : Nat) ∧
      episodeAffection.ideaInvolvesBodyNature j (9 : Nat) := by
  obtain ⟨b,_,db,each⟩ :=
    Extended.II16c1Pointwise perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
      episodeIIMindConstitution oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges
      oneMindBodyBridges episodeMotion episodeInteraction episodeAffection
      (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have hb : b = (4 : Nat) := db.2
  subst b
  obtain ⟨i,ri,pi,ownI,externalI⟩ :=
    each (8 : Nat) false (modelBody 8 (by decide)) (by decide : (8 : Nat) ≠ 4) ⟨rfl,rfl⟩
  obtain ⟨j,rj,pj,ownJ,externalJ⟩ :=
    each (9 : Nat) true (modelBody 9 (by decide)) (by decide : (9 : Nat) ≠ 4) ⟨rfl,rfl⟩
  exact ⟨i,j,pi,pj,ri,rj,ownI,externalI,ownJ,externalJ⟩

/-- The earlier untagged model lacks essence-directed ideas for
    its actual parts even after its constitutive causes are added. -/
theorem concreteII15MissingInputs :
    (¬ ∃ e, perceptionBase.ideatum e = .essence (5 : Nat)) ∧
    episodeBodyParts.bodyPartOf (6 : Nat) (4 : Nat) ∧
    perceptionBase.causes (6 : Nat) (.existence (4 : Nat)) := by
  refine ⟨?_,⟨rfl,.inr (.inl rfl)⟩,.inr ⟨by decide,.inr ⟨rfl,by decide,by decide⟩⟩⟩
  rintro ⟨i,eq⟩
  exact EthicaTarget.noConfusion eq

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.bothExternalBodiesInvolvedInPerception
#print axioms EthicaPartII.Audit.concreteII15MissingInputs
