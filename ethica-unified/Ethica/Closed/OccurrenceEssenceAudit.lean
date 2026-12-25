import Ethica.Closed.AlignedOccurrenceModel

namespace EthicaClosed.Audit
open EthicaPartI EthicaPartI.Audit EthicaPartII EthicaPartII.Audit

/-- The causal concept of the represented body is extension; that
is not the formal attribute of the idea which represents the body. -/
def occurrenceEssenceLaws : EssenceInvolvementBridges occurrenceEpisode where
  representsActualEssence i x := occurrenceBase.ideatum i = .existence x ∧ occurrenceBase.FiniteDeterminate x
  involvesAttributeConcept i a := ∃ x, occurrenceBase.ideatum i = .existence x ∧ occurrenceBase.ofAttribute x a
  involvesEternalInfiniteDivineEssence i g := occurrenceBase.God g ∧
    ∃ a, occurrenceBase.AttributeOf a g ∧ occurrenceBase.AttributeEternal a g ∧
      ∃ x, occurrenceBase.ideatum i = .existence x ∧ occurrenceBase.ofAttribute x a
  b45ActualModeHasAttributedEssenceIdea := by
    intro g x i hg hf eq inside
    have gn : g = (0 : Nat) := hg.1.1
    have gx : (3 : Nat) ≤ (show Nat from x) := hf.2.1
    have nx : (show Nat from x) ≠ 0 := by omega
    exact ⟨occurrenceAttribute x,gn,⟨nx,rfl⟩,⟨g,hg.1,nx,gn⟩,eq,hf⟩
  b45KnowledgeOfEffectUnderAttributeInvolvesAttribute := by
    intro g x a i eq essence formal _
    obtain ⟨_,t,te,ta⟩ := formal
    have q : x = t := EthicaTarget.existence.inj te
    subst t
    exact ⟨x,eq,ta⟩
  b45AttributeConveysDivineEssence _ a _ hg ag eternal attr := ⟨hg,a,ag,eternal,attr⟩

theorem occurrenceEffectIdeaInvolvesDivineEssence :
    occurrenceEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 8) (0 : Nat) ∧
    occurrenceEssenceLaws.involvesAttributeConcept (Sum.inl 8) (1 : Nat) ∧
    occurrenceEpisode.formalCauseAsAttribute (0 : Nat) (2 : Nat)
      (.existence (occurrenceEpisode.ideaMode (Sum.inl 8))) := by
  have hg : occurrenceBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have attr1 : occurrenceBase.AttributeOf (1 : Nat) (0 : Nat) := rfl
  have eternal : occurrenceBase.AttributeEternal (1 : Nat) (0 : Nat) := fun _ _ _ => trivial
  have repr : occurrenceEssenceLaws.involvesAttributeConcept (Sum.inl 8) (1 : Nat) :=
    ⟨(8 : Nat),rfl,occurrenceParallelWitness.2.2.2.2.1⟩
  exact ⟨occurrenceEssenceLaws.b45AttributeConveysDivineEssence _ _ _ hg attr1 eternal repr,
    repr,(occurrenceFormalCauseIsOnlyThought 0 (.inl 8) hg).1⟩

/-- The actual primary idea of body 4, used by the II.47 route, is
not the idea of the bodily effect 8, and both are distinguished
from the projected common feature still to be constructed. -/
theorem occurrencePrimaryIdeaInvolvesDivineEssence :
    occurrenceEpisode.primaryIdeaFor (Sum.inl 4) (3 : Nat) ∧
    occurrenceEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    occurrenceEpisode.Body (4 : Nat) ∧ occurrenceEpisode.Body (8 : Nat) ∧
    occurrenceEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 4) (0 : Nat) ∧
    occurrenceEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 8) (0 : Nat) ∧
    (Sum.inl 4 : IdeaCoordinate) ≠ Sum.inl 8 := by
  have hg : occurrenceBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have a4 : occurrenceBase.ofAttribute (4 : Nat) (1 : Nat) := occurrenceParallelWitness.2.2.2.1
  have a8 : occurrenceBase.ofAttribute (8 : Nat) (1 : Nat) := occurrenceParallelWitness.2.2.2.2.1
  have body4 : occurrenceEpisode.Body (4 : Nat) :=
    ⟨⟨(0 : Nat),hg.1,a4.1,rfl⟩,(0 : Nat),(1 : Nat),hg,rfl,rfl,a4,a4⟩
  have body8 : occurrenceEpisode.Body (8 : Nat) :=
    ⟨⟨(0 : Nat),hg.1,a8.1,rfl⟩,(0 : Nat),(1 : Nat),hg,rfl,rfl,a8,a8⟩
  have divine : occurrenceEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 4) (0 : Nat) :=
    occurrenceEssenceLaws.b45AttributeConveysDivineEssence
      (0 : Nat) (1 : Nat) _ hg rfl (fun _ _ _ => trivial) ⟨(4 : Nat),rfl,a4⟩
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,body4,body8,divine,
    occurrenceEffectIdeaInvolvesDivineEssence.1,by decide⟩

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.occurrenceEssenceLaws
#print axioms EthicaClosed.Audit.occurrenceEffectIdeaInvolvesDivineEssence

#print axioms EthicaClosed.Audit.occurrencePrimaryIdeaInvolvesDivineEssence
