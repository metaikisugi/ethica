import Ethica.Closed.JoinedEternalModel
import Ethica.Closed.IntuitiveDerivation

namespace EthicaClosed.Audit
open EthicaPartI.Audit EthicaPartII EthicaPartII.Audit

def joinedEssenceInvolvement : EssenceInvolvementBridges taggedEpisode where
  representsActualEssence i x := taggedBase.ideatum i = .existence x ∧ taggedBase.FiniteDeterminate x
  involvesAttributeConcept i a := ∃ x, taggedBase.ideatum i = .existence x ∧ taggedBase.ofAttribute x a
  involvesEternalInfiniteDivineEssence i g := taggedBase.God g ∧
    ∃ a, taggedBase.AttributeOf a g ∧ taggedBase.AttributeEternal a g ∧
      ∃ x, taggedBase.ideatum i = .existence x ∧ taggedBase.ofAttribute x a
  b45ActualModeHasAttributedEssenceIdea := by
    intro g x i hg hf eq _
    have nonzero : x ≠ (0 : Nat) := by
      have le : (3 : Nat) ≤ x := hf.2.1
      intro zero
      rw [zero] at le
      contradiction
    exact ⟨(1 : Nat),hg.1.1,⟨nonzero,rfl⟩,⟨g,hg.1,⟨nonzero,hg.1.1⟩⟩,eq,hf⟩
  b45KnowledgeOfEffectUnderAttributeInvolvesAttribute := by
    intro g x a i eq essence formal _
    exact ⟨x,eq,fun zero => (by decide : ¬ (3 : Nat) ≤ 0) (zero ▸ essence.2.2.1),formal.2⟩
  b45AttributeConveysDivineEssence _ _ _ hg ag eternal overlap :=
    ⟨hg,_,ag,eternal,overlap⟩

def joinedDivineFeature : ThroughVEternalKnowledge.DivineFeatureContext joinedVEternalUnderstanding where
  motion := taggedMotion
  interaction := taggedInteraction
  content := taggedAffection
  involvement := joinedEssenceInvolvement
  common := taggedCommon
  notions := taggedCommonNotion
  knowledge :=
    { divineEssenceFeature := fun _ => (4 : Nat)
      b46EssenceIsCommonAtBothScales := fun _ _ _ => taggedCommonFeature _
      b47AccessibleConcreteAffection := by
        intro h b g hu direct body hg
        exact ⟨(8 : Nat),false,positiveIsBody 8 (by decide),⟨direct.2,rfl⟩,direct.2⟩
      b46AffectionPreservesDivineAspect := fun _ _ _ _ _ _ _ joint => ⟨joint,rfl⟩ }

/-- Changing only the derivation relation cannot suffice. All formal
idea modes have coordinates at least 10, whereas this fixed finite
mind is the adequate cause only of effect 4 in this interpretation. -/
theorem joinedMindIsNotAdequateCauseOfAnyIdeaMode (q : IdeaCoordinate) :
    ¬ pilotAffect.AdequateCause (3 : Nat) (taggedEpisode.ideaMode q) := by
  intro adequateCause
  have sufficient := adequateCause.2
  cases q with
  | inl n =>
    change ((3 : Nat) = 0 ∧ n + 10 ≠ 0) ∨
      ((3 : Nat) ≠ 0 ∧ n + 10 = 4) at sufficient
    omega
  | inr n =>
    change ((3 : Nat) = 0 ∧ n + 100 ≠ 0) ∨
      ((3 : Nat) ≠ 0 ∧ n + 100 = 4) at sufficient
    omega

/-- The actual II.47 result in this interpretation has one possible feature
token. Neither the selected token nor the earlier distinct candidate
provides the missing intuitive-causal route. -/
theorem joinedDivineFeatureSeedMissesPilotDerivation :
    (∃ k, taggedCommonNotion.isIdeaOfFeature k (4 : Nat) ∧
      taggedEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧ taggedEpisode.AdequateIdea k) ∧
    (∀ k, taggedCommonNotion.isIdeaOfFeature k (4 : Nat) →
      ¬ pilotInsightDerivation.followsInMind [k] (.inr 4) (3 : Nat)) ∧
    ¬ pilotAffect.AdequateCause (3 : Nat) (taggedEpisode.ideaMode (.inr 4)) := by
  let J := joinedDivineFeature
  obtain ⟨_,_,_,_,_,k,_,_,_,_,_,_,feature,seen,adequate⟩ :=
    joinedVEternal.constitutionLayer.II47 J.motion J.interaction J.content J.involvement
      J.common J.notions J.knowledge (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  refine ⟨⟨k,feature,seen,adequate⟩,?_,?_⟩
  · intro q fq d
    have shape : q = (Sum.inr 4 : IdeaCoordinate) := fq.1
    subst q
    exact (by decide : [Sum.inr (4 : Nat)] ≠ ([Sum.inl 13] : List IdeaCoordinate)) d.1
  · exact joinedMindIsNotAdequateCauseOfAnyIdeaMode (.inr 4)

/-- With the tagged perception of this mind kept fixed, the only
available idea bearing an essence tag is the very same idea
selected as the divine feature. This statement does not depend
on the chosen derivation or causal/explanatory relations. -/
theorem joinedEssenceOutputMustBeDivineSeed (k q : IdeaCoordinate) (x : Nat)
    (feature : taggedCommonNotion.isIdeaOfFeature k (4 : Nat))
    (seen : taggedEpisode.perceivesOccurrenceIdea (3 : Nat) q)
    (representsEssence : taggedBase.ideatum q = .essence x) :
    q = k ∧ x = (4 : Nat) := by
  have hk : k = (Sum.inr 4 : IdeaCoordinate) := feature.1
  rcases seen.1 with hp | hp | hq
  · subst q
    have bad : EthicaTarget.existence (3 : Nat) = EthicaTarget.essence x := representsEssence
    exact (EthicaTarget.noConfusion bad)
  · subst q
    have bad : EthicaTarget.existence (13 : Nat) = EthicaTarget.essence x := representsEssence
    exact (EthicaTarget.noConfusion bad)
  · subst q
    have same : EthicaTarget.essence (4 : Nat) = EthicaTarget.essence x := representsEssence
    exact ⟨hk.symm,(EthicaTarget.essence.inj same).symm⟩

/-- II.47 is realized, but no distinct, actually perceived singular
essence can be derived in this fixed representation under the
literal essence-tag reading. Merely changing explanatory force
or replacing one derivation edge by its converse does not help. -/
theorem joinedNoDistinctEssenceConclusionFromActualFeature :
    (∃ k, taggedCommonNotion.isIdeaOfFeature k (4 : Nat) ∧
      taggedEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧ taggedEpisode.AdequateIdea k) ∧
    ¬ (∃ k q x, taggedCommonNotion.isIdeaOfFeature k (4 : Nat) ∧
      taggedEpisode.perceivesOccurrenceIdea (3 : Nat) q ∧ taggedBase.ideatum q = .essence x ∧ q ≠ k) := by
  refine ⟨joinedDivineFeatureSeedMissesPilotDerivation.1,?_⟩
  rintro ⟨k,q,x,feature,seen,rep,distinct⟩
  exact distinct (joinedEssenceOutputMustBeDivineSeed k q x feature seen rep).1

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.joinedDivineFeatureSeedMissesPilotDerivation
#print axioms EthicaClosed.Audit.joinedMindIsNotAdequateCauseOfAnyIdeaMode

#print axioms EthicaClosed.Audit.joinedEssenceOutputMustBeDivineSeed
#print axioms EthicaClosed.Audit.joinedNoDistinctEssenceConclusionFromActualFeature
