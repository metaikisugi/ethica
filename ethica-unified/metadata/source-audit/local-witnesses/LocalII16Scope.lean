import Ethica.Closed.DivineFeatureOccurrenceModel

namespace EthicaOriginalLocal

open EthicaPartI EthicaPartII

/-- I.A4 is about the cognition of the particular effect. Index the
    content by the idea actually representing that effect, not an
    unrelated idea or every fact about the two bodies. -/
def ii16CausalInvolvement (S : CoreModel) (N : Vocabulary S.val)
    (i : S.val.Idea) (owner : S.val.Thing) (o : S.val.Operation)
    (cause : S.val.Thing) : Prop :=
  N.occurrenceRepresentedBy i owner o ∧
    S.val.dependsForKnowledge (.operation owner o) cause ∧
    S.val.includesInKnowledge (.operation owner o) cause

/-- If 'follows from the two natures' is read in the same-operation
    causal sense, the literal directed content of I.A4 suffices. -/
theorem ii16BothSameOperationCausesEnterItsIdea
    (S : CoreModel) (N : Vocabulary S.val)
    (i : S.val.Idea) (owner external : S.val.Thing) (o : S.val.Operation)
    (repr : N.occurrenceRepresentedBy i owner o)
    (ownCause : S.val.causes owner (.operation owner o))
    (outsideCause : S.val.causes external (.operation owner o)) :
    ii16CausalInvolvement S N i owner o owner ∧
      ii16CausalInvolvement S N i owner o external :=
  ⟨⟨repr, Core.A4 S owner _ ownCause⟩,⟨repr, Core.A4 S external _ outsideCause⟩⟩

open EthicaClosed.Audit

/-- Nonvacuous instance in the same feature model used for the later
    knowledge-and-affect comparison. Having both sources in one's idea
    is compatible with that particular idea being inadequate. -/
theorem ii16BothActualBodiesInvolvedThoughAffectionIdeaIsConfused :
    (4 : Nat) ≠ 108 ∧ featureEpisode.Body (4 : Nat) ∧ featureEpisode.Body (108 : Nat) ∧
    ii16CausalInvolvement featureCore featureEpisode (Sum.inl 8) (4 : Nat) false (4 : Nat) ∧
    ii16CausalInvolvement featureCore featureEpisode (Sum.inl 8) (4 : Nat) false (108 : Nat) ∧
    featureEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    ¬ featureEpisode.AdequateIdea (Sum.inl 8) := by
  have joint : featureMotion.jointlyDeterminesEffect (4 : Nat) (108 : Nat) false :=
    ⟨rfl,rfl,rfl⟩
  have p := featureInteraction.ax1BothNaturesParticipate _ _ _ joint
  have c₁ := featureContent.b16ParticipantIsKnowledgeRelevantCause
    (4 : Nat) (108 : Nat) (4 : Nat) false joint (.inl rfl) p.1
  have c₂ := featureContent.b16ParticipantIsKnowledgeRelevantCause
    (4 : Nat) (108 : Nat) (108 : Nat) false joint (.inr rfl) p.2
  have content := ii16BothSameOperationCausesEnterItsIdea featureCore featureEpisode
    (Sum.inl 8) (4 : Nat) (108 : Nat) false ⟨rfl,rfl⟩ c₁ c₂
  exact ⟨by decide,featureOwnBody,featureExternalBody,
    content.1,content.2,⟨.inl rfl,rfl⟩,featureProjectionFromThisAffection.1⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii16BothSameOperationCausesEnterItsIdea
#print axioms EthicaOriginalLocal.ii16BothActualBodiesInvolvedThoughAffectionIdeaIsConfused
