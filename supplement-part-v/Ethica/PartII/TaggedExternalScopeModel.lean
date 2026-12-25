import Ethica.PartII.TaggedCompositionModel
import Ethica.PartII.II38ToII40

namespace EthicaPartII.Audit
open EthicaPartI.Audit

theorem taggedInteraction : InteractionLaws taggedMotion :=
  ⟨episodeInteraction.ax1BothNaturesParticipate,episodeInteraction.ax2Reflection⟩

private theorem taggedSources (b e : Nat) (o : Bool)
    (joint : taggedMotion.jointlyDeterminesEffect b e o) : e = 8 ∨ e = 9 := by
  cases o
  · exact .inl joint.2
  · exact .inr joint.2

def taggedAffection : AffectionContent taggedMotion where
  ideaInvolvesBodyNature i c := i = (Sum.inl 3 : IdeaCoordinate) ∧
    (c = (0 : Nat) ∨ c = (5 : Nat) ∨ c = (4 : Nat) ∨ c = (8 : Nat) ∨ c = (9 : Nat))
  b16ParticipantIsKnowledgeRelevantCause := episodeAffection.b16ParticipantIsKnowledgeRelevantCause
  b16KnowledgeDependenceYieldsContent := by
    intro x c o i ri depends _
    have hx : x = (4 : Nat) := ri.2
    subst x
    rcases depends with z | ⟨_,five⟩ | ⟨_,participants⟩
    · exact ⟨ri.1,.inl z⟩
    · exact ⟨ri.1,.inr (.inl five)⟩
    · exact ⟨ri.1,.inr (.inr participants)⟩
  b16AffectionMakesBodilyOccurrence := fun _ _ _ _ _ joint => joint.1

private theorem formalPredecessorObject (x : Nat) (j : IdeaCoordinate)
    (q : OperativeIdeaState taggedEpisode taggedBase.actualCase)
    (rj : taggedBase.ideatum j = .existence x)
    (cause : taggedBase.causes (taggedEpisode.ideaMode q.val.1) (.existence (taggedEpisode.ideaMode j))) :
    taggedBase.ideatum q.val.1 = .existence (x+1) := by
  have jx := existenceTag j x rj
  subst j
  obtain ⟨y,ry,_⟩ := q.property.1
  have ty := existenceTag q.val.1 y ry
  let n : Nat := y
  have fq : taggedEpisode.ideaMode q.val.1 = n+10 := by rw [ty]; rfl
  have cc : taggedBase.causes (n+10) (.existence (x+10)) := fq ▸ cause
  change n+10 = 0 ∨ (3 ≤ x+10 ∧ (n+10 = x+10+1 ∨ (x+10 = 4 ∧ 6 ≤ n+10 ∧ n+10 ≤ 9))) at cc
  have step : n = x+1 := by rcases cc with z | ⟨_,ss | ⟨bad,_⟩⟩ <;> omega
  exact step ▸ ry

private theorem lacksHistory (x : Nat) (i j : IdeaCoordinate)
    (q : OperativeIdeaState taggedEpisode taggedBase.actualCase)
    (hi : i = Sum.inl 3) (notThree : x ≠ 3)
    (rj : taggedBase.ideatum j = .existence x)
    (cause : taggedBase.causes (taggedEpisode.ideaMode q.val.1) (.existence (taggedEpisode.ideaMode j))) :
    ∃ c, taggedBase.ideatum q.val.1 = .existence c ∧ taggedIndependentHistory.requiredToExplain x c ∧
      ¬ taggedIndependentHistory.availableInIdea i c := by
  subst i
  refine ⟨x+1,formalPredecessorObject x j q rj cause,.inl rfl,?_⟩
  rintro (h | h)
  · exact h.2.1 rfl
  · change x+1 = 4 at h
    omega

theorem taggedExternalHistory : ExternalScopeBridges taggedAffection taggedIndependentHistory where
  b25ExternalBodyHasIndependentlyCausedIdea := by
    intro b e o i joint repr
    let x : Nat := e
    have bound : 3 ≤ x := by
      rcases taggedSources b e o joint with h | h
      · have z : x = 8 := h; omega
      · have z : x = 9 := h; omega
    exact ⟨(Sum.inl x : IdeaCoordinate),false,rfl,taggedFinite x bound,trivial⟩
  b25ExternalHistoryNotAvailableFromInteraction := by
    intro e i j q involve ri cause
    let x : Nat := e
    have notThree : x ≠ 3 := by
      have alt : x = 0 ∨ x = 5 ∨ x = 4 ∨ x = 8 ∨ x = 9 := involve.2
      rcases alt with h | h | h | h | h <;> omega
    obtain ⟨d,_,needed,missing⟩ := lacksHistory x i j q involve.1 notThree ri cause
    exact ⟨d,needed,missing⟩


theorem taggedOwnHistory : OwnBodyScopeBridges taggedAffection taggedIndependentHistory where
  b27BodyAsIndividualHasAlternativeCausalState := by
    intro b e o i joint repr
    have eq : b = (4 : Nat) := repr.2
    subst b
    exact ⟨(Sum.inl 4 : IdeaCoordinate),false,rfl,taggedFinite 4 (by decide),trivial⟩
  b27AlternativeBodyExplanationNotGivenInTheAffection :=
    taggedExternalHistory.b25ExternalHistoryNotAvailableFromInteraction

def taggedImagination : ImaginationVocabulary taggedParts where
  affectAt := episodeImagination.affectAt
  blocksPresence := episodeImagination.blocksPresence
  presentsAsHere h e i _ := h = (3 : Nat) ∧ i = (Sum.inl 3 : IdeaCoordinate) ∧
    (e = (8 : Nat) ∨ e = (9 : Nat))
  returnedFromTrace := episodeImagination.returnedFromTrace
  remembersAt := episodeImagination.remembersAt

theorem taggedExternalPerception : ExternalPerceptionBridges taggedParts taggedImagination where
  b26PresentedThingLinksToIdeaOfThisBody := by
    intro h b e t j db ne primary rj img
    obtain ⟨i,_,present⟩ := img
    have bj : j = (Sum.inl 4 : IdeaCoordinate) := primary.1
    subst j
    refine ⟨(Sum.inl e : IdeaCoordinate),rfl,.inr ⟨by decide,.inr ⟨rfl,?_,?_⟩⟩⟩
    · exact present.2.2.elim (fun h => h.symm ▸ (by decide : 6 ≤ (8 : Nat)))
        (fun h => h.symm ▸ (by decide : 6 ≤ (9 : Nat)))
    · exact present.2.2.elim (fun h => h.symm ▸ (by decide : (8 : Nat) ≤ 9))
        (fun h => h.symm ▸ (by decide : (9 : Nat) ≤ 9))
  b26CauseBelongsToBodilyAffectionHistory := by
    intro h b e t j db rj ne cause img
    obtain ⟨i,seen,present⟩ := img
    have bi : i = (Sum.inl 3 : IdeaCoordinate) := present.2.1
    subst i
    exact present.2.2.elim (fun eq => ⟨false,_,⟨db.2,eq⟩,⟨rfl,db.2⟩,seen,present⟩)
      (fun eq => ⟨true,_,⟨db.2,eq⟩,⟨rfl,db.2⟩,seen,present⟩)

def taggedCommon : CommonalityVocabulary taggedEpisode where
  hasFeature a _ := a = (4 : Nat)
  partOf := taggedParts.bodyPartOf
  featureConceivedWhenBearerIs := by
    intro a x w ha _ _
    have h4 : a ≠ (3 : Nat) := fun eq => (by decide : (3 : Nat) ≠ 4) (eq.symm.trans ha)
    exact .inr h4

theorem taggedCommonFeature (fam : Nat → Prop) :
    CommonInFamily taggedEpisode taggedCommon fam (4 : Nat) :=
  ⟨fun _ _ => rfl,fun _ _ _ _ => Iff.rfl⟩

def taggedCommonNotion : CommonNotionBridges taggedEpisode taggedCommon taggedAffection where
  isIdeaOfFeature i a := i = (Sum.inr 4 : IdeaCoordinate) ∧ a = (4 : Nat)
  actsThroughFeature b e o a := taggedMotion.jointlyDeterminesEffect b e o ∧ a = (4 : Nat)
  preservesFeatureMark _ a _ := a = (4 : Nat)
  extensionFeature _ := (4 : Nat)
  b38InvariantFeatureCarriedInThisAffection := fun _ _ _ _ _ _ _ _ _ relevant _ _ _ _ _ => relevant.2
  b38ProjectionOfFeaturePreservesAccessAndMarks := by
    intro h i a seen marks
    exact ⟨(Sum.inr 4 : IdeaCoordinate),⟨rfl,marks (Sum.inl 0 : IdeaCoordinate) trivial⟩,
      ⟨.inr (.inr rfl),seen.2⟩,fun _ _ _ => .inl (fun e => Sum.noConfusion e)⟩
  b38cSharedExtensionGivesPartWholeFeature := fun _ _ _ => taggedCommonFeature _
  b38cAccessToAnAffectionThroughThisExtension := by
    intro h b a hu db body ext own
    exact ⟨(8 : Nat),false,positiveIsBody 8 (by decide),⟨db.2,rfl⟩,db.2,⟨⟨db.2,rfl⟩,rfl⟩⟩

theorem oneAffectionIsPartialButItsCommonNotionAdequate :
    ¬ AdequatelyExplains taggedIndependentHistory (Sum.inl 3 : IdeaCoordinate) (8 : Nat) ∧
    ¬ AdequatelyExplains taggedIndependentHistory (Sum.inl 3 : IdeaCoordinate) (4 : Nat) ∧
    ¬ taggedEpisode.AdequateIdea (Sum.inl 3 : IdeaCoordinate) ∧
    ∃ k, taggedCommonNotion.isIdeaOfFeature k (4 : Nat) ∧ taggedEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧
      taggedEpisode.AdequateIdea k := by
  have ext := Extended.II25 taggedExtended taggedII taggedFiniteIdeas taggedMotion taggedInteraction
    taggedAffection taggedIndependentHistory taggedExternalHistory (4 : Nat) (8 : Nat) false
    (Sum.inl 3 : IdeaCoordinate) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have own := Extended.II27 taggedExtended taggedII taggedFiniteIdeas taggedMotion taggedInteraction
    taggedAffection taggedIndependentHistory taggedOwnHistory (4 : Nat) (8 : Nat) false
    (Sum.inl 3 : IdeaCoordinate) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  let family : Nat → Prop := fun x => x = 4 ∨ x = 8
  obtain ⟨b,_,db,adequateFeature⟩ :=
    Extended.II39 taggedExtended taggedII taggedHumanEssence taggedMindConstitution taggedMindPart
      taggedFiniteIdeas taggedOccurrences taggedMindBody taggedMotion taggedInteraction taggedAffection
      taggedCommon taggedCommonNotion family (4 : Nat) (3 : Nat) (0 : Nat) rfl trivial
      (mixedGodAt (O := Bool)) (taggedCommonFeature family)
  have hb : b = (4 : Nat) := db.2
  subst b
  refine ⟨ext.2,own.2,?_,adequateFeature (8 : Nat) false (.inl rfl) (.inr rfl)
    ⟨rfl,rfl⟩ rfl ⟨⟨rfl,rfl⟩,rfl⟩⟩
  intro all
  exact (all (Sum.inr 99 : IdeaCoordinate) trivial).elim (fun n => n rfl) (fun n => n rfl)

theorem imaginedExternalObjectWithUnexplainedHistory :
    ∃ i, taggedEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧
      taggedImagination.presentsAsHere (3 : Nat) (8 : Nat) i true ∧
      ¬ AdequatelyExplains taggedIndependentHistory i (8 : Nat) := by
  obtain ⟨b,db,each⟩ :=
    Extended.II26c taggedExtended taggedII taggedHumanEssence taggedMindConstitution taggedMindPart
      taggedFiniteIdeas taggedOccurrences taggedMindBody taggedMotion taggedParts taggedImagination
      taggedExternalPerception taggedInteraction taggedAffection taggedIndependentHistory taggedExternalHistory
      (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have hb : b = (4 : Nat) := db.2
  subst b
  exact each (8 : Nat) true (by decide : (8 : Nat) ≠ 4)
    ⟨(Sum.inl 3 : IdeaCoordinate),⟨.inl rfl,rfl⟩,rfl,rfl,.inl rfl⟩

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.oneAffectionIsPartialButItsCommonNotionAdequate
#print axioms EthicaPartII.Audit.imaginedExternalObjectWithUnexplainedHistory
