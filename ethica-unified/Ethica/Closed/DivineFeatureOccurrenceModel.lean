import Ethica.Closed.OccurrenceEssenceAudit

namespace EthicaClosed.Audit
open EthicaPartI EthicaPartI.Audit EthicaPartII EthicaPartII.Audit

/-- An interaction has two bodily contributors, while the already
aligned finite existence causes have not been changed. The additional
edge is for the joint particular operation of body 4, not its existence. -/
def featureJointOperationEdge (c : Nat) : EthicaTarget Nat Bool → Prop
  | .operation b o => c = 4 ∧ b = 4 ∧ o = false
  | _ => False

/-- Current finite nature effects stay inside the attributed sector.
This does not weaken the actual existence and operation edges. -/
def scopedFiniteNature (x y : Nat) : Prop :=
  occurrenceAttribute x = occurrenceAttribute y ∧
  (occurrenceBase.followsFromFiniteNature x y ∨ (3 ≤ x ∧ y = occurrenceNext x))

abbrev featureBase : EthicaPartI := { occurrenceBase with
  followsFromFiniteNature := scopedFiniteNature
  causes := fun c t => occurrenceBase.causes c t ∨ featureJointOperationEdge c t
  dependsForKnowledge := fun t c => occurrenceBase.dependsForKnowledge t c ∨ featureJointOperationEdge c t
  includesInKnowledge := fun t c => occurrenceBase.includesInKnowledge t c ∨ featureJointOperationEdge c t }

def featureCore : EthicaPartI.CoreModel := by
  let o := occurrenceCore.property
  exact ⟨featureBase,o.d1,o.d2Cross,o.d3,o.d5,o.a1,o.a2,
    ⟨fun _ _ _ _ => trivial,fun _ _ none _ => none ⟨(0 : Nat),.inl (.inl rfl),rfl⟩⟩,
    fun _ _ edge => ⟨edge,edge⟩,o.a5,o.a6,o.a7⟩

def featureEpisode : EthicaPartII.Vocabulary featureBase where
  formsConcept m _ := m = (3 : Nat)
  conceptFollowsThinking m _ := m = (3 : Nat)
  mindActsInConcept m _ := m = (3 : Nat)
  seeminglyReceivesFromIdeatum _ _ := False
  genuineIntrinsicIdeaMark _ := True
  hasIntrinsicIdeaMark i mark :=
    (i ≠ (Sum.inl 3 : IdeaCoordinate) ∧ i ≠ (Sum.inl 8 : IdeaCoordinate)) ∨
      mark ≠ (Sum.inr 99 : IdeaCoordinate)
  ideaHeldBy _ m := m = (3 : Nat) ∨ m = (1 : Nat)
  ideaMode := occurrenceMode
  comprehensiveIdeaOf i g := i = (Sum.inl 0 : IdeaCoordinate) ∧ g = (0 : Nat)
  comprehensiveContent _ _ := True
  formalEssenceInAttribute _ a := a = (1 : Nat)
  objectiveIncludedIn i root := (∃ n : Nat, i = (Sum.inr n : IdeaCoordinate)) ∧
    root = (Sum.inl 0 : IdeaCoordinate)
  ideaRepresentsTemporalExistence i x := i = (Sum.inr x : IdeaCoordinate)
  ideaConnection i j := match (show IdeaCoordinate from i) with
    | .inl c => featureBase.causes c (featureBase.ideatum j)
    | .inr _ => False
  occurrenceRepresentedBy i x _ := i = (Sum.inl 8 : IdeaCoordinate) ∧ x = (4 : Nat)
  primaryIdeaFor i h := i = (Sum.inl 4 : IdeaCoordinate) ∧ h = (3 : Nat)
  divineIdeaQuaMind i h := (i = (Sum.inl 8 : IdeaCoordinate) ∨ i = (Sum.inl 3 : IdeaCoordinate) ∨ i = (Sum.inl 13 : IdeaCoordinate) ∨ i = (Sum.inr 4 : IdeaCoordinate) ∨ i = (Sum.inr 6 : IdeaCoordinate)) ∧ h = (3 : Nat)
  perceivesOccurrenceIdea h i := (i = (Sum.inl 8 : IdeaCoordinate) ∨ i = (Sum.inl 3 : IdeaCoordinate) ∨ i = (Sum.inl 13 : IdeaCoordinate) ∨ i = (Sum.inr 4 : IdeaCoordinate) ∨ i = (Sum.inr 6 : IdeaCoordinate)) ∧ h = (3 : Nat)
  humanComposedOf h x i := h = (3 : Nat) ∧ x = (4 : Nat) ∧ i = (Sum.inl 4 : IdeaCoordinate)
  IntrinsicCase := episodeII.IntrinsicCase
  intrinsicCaseAdmissible := episodeII.intrinsicCaseAdmissible
  intrinsicExists := episodeII.intrinsicExists
  intrinsicConceptAvailable := episodeII.intrinsicConceptAvailable
  extendsAttribute := episodeII.extendsAttribute
  human := episodeII.human
  mind := episodeII.mind
  thinks := episodeII.thinks
  timeNoLater l r := l = false ∨ r = true
  intrinsicNatureFixesDurationEnd := episodeII.intrinsicNatureFixesDurationEnd
  causesExistenceAlsoFixesDurationEnd := episodeII.causesExistenceAlsoFixesDurationEnd
  morePerfection := episodeII.morePerfection
  jointlyProduces := episodeII.jointlyProduces
  nonIdeaThoughtOf := episodeII.nonIdeaThoughtOf
  affectionOfMind := episodeII.affectionOfMind
  affectIdeatum := episodeII.affectIdeatum
  sensedAffection := episodeII.sensedAffection
  sensesOrPerceives := episodeII.sensesOrPerceives
  particularThought (x : Nat) := occurrenceAssigned x 2
  particularExtension (x : Nat) := x = 8 ∨ chainBodily x
  conceptInvolvesAttribute := featureBase.ofAttribute
  objectOccurrence := episodeII.objectOccurrence
  partOfInfiniteIntellect := episodeII.partOfInfiniteIntellect
  directMindObject := episodeII.directMindObject
  formalCauseAsAttribute g a target :=
    g = (0 : Nat) ∧ ∃ x, target = .existence x ∧ featureBase.ofAttribute x a

def featureMotion : BodyMotion featureEpisode where
  motionAt := episodeMotion.motionAt
  admissibleTime := episodeMotion.admissibleTime
  simpleBody := episodeMotion.simpleBody
  isMotionRestOperation := episodeMotion.isMotionRestOperation
  operationAgreesWithState := episodeMotion.operationAgreesWithState
  jointlyDeterminesEffect (b e : Nat) (o : Bool) := b = 4 ∧ e = 108 ∧ o = false
  participatesInEffectNature (x : Nat) (o : Bool) := (x = 4 ∨ x = 108) ∧ o = false
  impactAgainstImmovableBody := episodeMotion.impactAgainstImmovableBody
  equalityOfIncidentAndReflectedAngle := episodeMotion.equalityOfIncidentAndReflectedAngle
  reflectionContinuesMotion := episodeMotion.reflectionContinuesMotion

theorem featureInteraction : InteractionLaws featureMotion :=
  ⟨fun _ _ _ h => ⟨⟨.inl h.1,h.2.2⟩,⟨.inr h.2.1,h.2.2⟩⟩,episodeInteraction.ax2Reflection⟩

def featureContent : AffectionContent featureMotion where
  ideaInvolvesBodyNature i c :=
    ∃ b o, featureEpisode.occurrenceRepresentedBy i b o ∧
      featureBase.dependsForKnowledge (.operation b o) c ∧
      featureBase.includesInKnowledge (.operation b o) c
  b16ParticipantIsKnowledgeRelevantCause := by
    intro x y c o joint which participates
    have x4 : x = (4 : Nat) := joint.1
    have y108 : y = (108 : Nat) := joint.2.1
    have ofalse : o = false := joint.2.2
    subst x; subst y; subst o
    rcases which with eq | eq
    · subst c; exact .inr ⟨rfl,rfl,rfl⟩
    · subst c; exact .inl (.inr ⟨by decide,rfl⟩)
  b16KnowledgeDependenceYieldsContent _ _ _ _ repr know inc := ⟨_,_,repr,know,inc⟩
  b16AffectionMakesBodilyOccurrence _ _ _ _ _ j := j.1

def featureCommon : CommonalityVocabulary featureEpisode where
  hasFeature (a x : Nat) := a = 4 ∧ occurrenceAssigned x 1
  partOf (p x : Nat) := p = x ∨ (p = 112 ∧ x = 4)
  featureConceivedWhenBearerIs _ _ _ h _ _ :=
    .inr (fun eq => (by decide : (3 : Nat) ≠ 4) (eq.symm.trans h.1))

theorem featureCommonToBodies : CommonInFamily featureEpisode featureCommon featureEpisode.Body (4 : Nat) := by
  have bodyOwn (x : Nat) (h : featureEpisode.Body x) : occurrenceAssigned x 1 := by
    obtain ⟨_,_,a,_,_,ea,xa,_⟩ := h
    have aa : a = (1 : Nat) := ea
    subst a
    exact xa
  refine ⟨fun x bx => ⟨rfl,bodyOwn x bx⟩,?_⟩
  intro x p bx px
  rcases px with eq | h
  · subst p; exact Iff.rfl
  · have q : p = (112 : Nat) := h.1
    subst p
    exact ⟨fun _ => ⟨rfl,bodyOwn x bx⟩,fun _ => ⟨rfl,⟨by decide,rfl⟩⟩⟩

theorem featureExternalBody : featureEpisode.Body (108 : Nat) := by
  have g : featureBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have a : featureBase.ofAttribute (108 : Nat) (1 : Nat) := ⟨by decide,rfl⟩
  exact ⟨⟨(0 : Nat),g.1,a.1,rfl⟩,⟨(0 : Nat),(1 : Nat),g,rfl,rfl,a,a⟩⟩

theorem featureOwnBody : featureEpisode.Body (4 : Nat) :=
  occurrencePrimaryIdeaInvolvesDivineEssence.2.2.1

def featureNotion : CommonNotionBridges featureEpisode featureCommon featureContent where
  isIdeaOfFeature i a := i = (Sum.inr 4 : IdeaCoordinate) ∧ a = (4 : Nat)
  actsThroughFeature b e o a := featureMotion.jointlyDeterminesEffect b e o ∧ a = (4 : Nat)
  preservesFeatureMark i a _ := i = (Sum.inl 8 : IdeaCoordinate) ∧ a = (4 : Nat)
  extensionFeature _ := (4 : Nat)
  b38InvariantFeatureCarriedInThisAffection _ _ _ _ _ _ _ _ _ relevant repr _ _ _ _ :=
    ⟨repr.1,relevant.2⟩
  b38ProjectionOfFeaturePreservesAccessAndMarks := by
    intro h i a seen marks
    obtain ⟨_,what⟩ := marks (Sum.inl 0 : IdeaCoordinate) trivial
    exact ⟨Sum.inr 4,⟨rfl,what⟩,⟨.inr (.inr (.inr (.inl rfl))),seen.2⟩,
      fun _ _ _ => .inl ⟨fun h => Sum.noConfusion h,fun h => Sum.noConfusion h⟩⟩
  b38cSharedExtensionGivesPartWholeFeature _ _ _ := featureCommonToBodies
  b38cAccessToAnAffectionThroughThisExtension := by
    intro h b a hu db own ext attr
    have b4 : b = (4 : Nat) := db.2
    subst b
    exact ⟨(108 : Nat),false,featureExternalBody,⟨rfl,rfl,rfl⟩,rfl,⟨⟨rfl,rfl,rfl⟩,rfl⟩⟩

/-- The instance follows the II.16 → II.38 steps in the very same
episode, not just the declaration of a feature token as adequate. -/
theorem featureProjectionFromThisAffection :
    ¬ featureEpisode.AdequateIdea (Sum.inl 8) ∧
    ∃ k, featureNotion.isIdeaOfFeature k (4 : Nat) ∧
      featureEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧
      featureEpisode.AdequateIdea k ∧ k ≠ Sum.inl 8 := by
  have joint : featureMotion.jointlyDeterminesEffect (4 : Nat) (108 : Nat) false := ⟨rfl,rfl,rfl⟩
  have repr : featureEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) false := ⟨rfl,rfl⟩
  have seen : featureEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) := ⟨.inl rfl,rfl⟩
  let p := featureInteraction.ax1BothNaturesParticipate _ _ _ joint
  have bodyContent (c : Nat) (which : c = 4 ∨ c = 108)
      (part : featureMotion.participatesInEffectNature c false) :
      featureContent.ideaInvolvesBodyNature (Sum.inl 8) c := by
    have ec := featureContent.b16ParticipantIsKnowledgeRelevantCause _ _ _ _ joint which part
    have kn := featureCore.property.a4 _ _ ec
    exact featureContent.b16KnowledgeDependenceYieldsContent _ _ _ _ repr kn.1 kn.2
  have marks := featureNotion.b38InvariantFeatureCarriedInThisAffection
    featureEpisode.Body (4 : Nat) (4 : Nat) (108 : Nat) false (Sum.inl 8)
    featureCommonToBodies featureOwnBody featureExternalBody ⟨joint,rfl⟩ repr
    (bodyContent 4 (.inl rfl) p.1) (bodyContent 108 (.inr rfl) p.2)
  obtain ⟨k,isFeature,access,retention⟩ :=
    featureNotion.b38ProjectionOfFeaturePreservesAccessAndMarks _ _ _ seen marks
  refine ⟨?_, k,isFeature,access,fun m real => retention m real (marks m real),?_⟩
  · intro a
    exact (a (Sum.inr 99) trivial).elim (fun w => w.2 rfl) (fun w => w rfl)
  · intro eq
    exact Sum.noConfusion (isFeature.1.symm.trans eq)

def featureEssenceLaws : EssenceInvolvementBridges featureEpisode where
  representsActualEssence i x := featureBase.ideatum i = .existence x ∧ featureBase.FiniteDeterminate x
  involvesAttributeConcept i a := ∃ x, featureBase.ideatum i = .existence x ∧ featureBase.ofAttribute x a
  involvesEternalInfiniteDivineEssence i g := featureBase.God g ∧
    ∃ a, featureBase.AttributeOf a g ∧ featureBase.AttributeEternal a g ∧
      ∃ x, featureBase.ideatum i = .existence x ∧ featureBase.ofAttribute x a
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

theorem featureEffectIdeaInvolvesDivineEssence :
    featureEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 8) (0 : Nat) ∧
    featureEssenceLaws.involvesAttributeConcept (Sum.inl 8) (1 : Nat) ∧
    featureEpisode.formalCauseAsAttribute (0 : Nat) (2 : Nat)
      (.existence (featureEpisode.ideaMode (Sum.inl 8))) := by
  have hg : featureBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have attr1 : featureBase.AttributeOf (1 : Nat) (0 : Nat) := rfl
  have eternal : featureBase.AttributeEternal (1 : Nat) (0 : Nat) := fun _ _ _ => trivial
  have repr : featureEssenceLaws.involvesAttributeConcept (Sum.inl 8) (1 : Nat) :=
    ⟨(8 : Nat),rfl,occurrenceParallelWitness.2.2.2.2.1⟩
  exact ⟨featureEssenceLaws.b45AttributeConveysDivineEssence _ _ _ hg attr1 eternal repr,
    repr,⟨rfl,_,rfl,occurrenceIdeaHasThoughtAttribute (.inl 8)⟩⟩

/-- The actual primary idea of body 4, used by the II.47 route, is
not the idea of the bodily effect 8, and both are distinguished
from the projected common feature still to be constructed. -/
theorem featurePrimaryIdeaInvolvesDivineEssence :
    featureEpisode.primaryIdeaFor (Sum.inl 4) (3 : Nat) ∧
    featureEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    featureEpisode.Body (4 : Nat) ∧ featureEpisode.Body (8 : Nat) ∧
    featureEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 4) (0 : Nat) ∧
    featureEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 8) (0 : Nat) ∧
    (Sum.inl 4 : IdeaCoordinate) ≠ Sum.inl 8 := by
  have hg : featureBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have a4 : featureBase.ofAttribute (4 : Nat) (1 : Nat) := occurrenceParallelWitness.2.2.2.1
  have a8 : featureBase.ofAttribute (8 : Nat) (1 : Nat) := occurrenceParallelWitness.2.2.2.2.1
  have body4 : featureEpisode.Body (4 : Nat) :=
    ⟨⟨(0 : Nat),hg.1,a4.1,rfl⟩,(0 : Nat),(1 : Nat),hg,rfl,rfl,a4,a4⟩
  have body8 : featureEpisode.Body (8 : Nat) :=
    ⟨⟨(0 : Nat),hg.1,a8.1,rfl⟩,(0 : Nat),(1 : Nat),hg,rfl,rfl,a8,a8⟩
  have divine : featureEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 4) (0 : Nat) :=
    featureEssenceLaws.b45AttributeConveysDivineEssence
      (0 : Nat) (1 : Nat) _ hg rfl (fun _ _ _ => trivial) ⟨(4 : Nat),rfl,a4⟩
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,body4,body8,divine,
    featureEffectIdeaInvolvesDivineEssence.1,by decide⟩


def featureDivineKnowledge :
    DivineKnowledgeBridges featureEpisode featureEssenceLaws featureCommon featureContent featureNotion where
  divineEssenceFeature _ := (4 : Nat)
  b46EssenceIsCommonAtBothScales _ _ _ := featureCommonToBodies
  b47AccessibleConcreteAffection := by
    intro h b g human direct own hg
    have hb : b = (4 : Nat) := direct.2
    subst b
    exact ⟨(108 : Nat),false,featureExternalBody,⟨rfl,rfl,rfl⟩,rfl⟩
  b46AffectionPreservesDivineAspect _ _ _ _ _ _ _ joint := ⟨joint,rfl⟩

/-- This instance uses the II.45 primary idea and the very occurrence
whose projection preserves the feature marks. It realizes the local
route of II.47, not the full ExtendedModel. -/
theorem featureConcreteDivineRoute :
    featureEpisode.primaryIdeaFor (Sum.inl 4) (3 : Nat) ∧
    featureEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 4) (0 : Nat) ∧
    featureEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) false ∧
    ∃ k, featureNotion.isIdeaOfFeature k (featureDivineKnowledge.divineEssenceFeature (0 : Nat)) ∧
      featureEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧ featureEpisode.AdequateIdea k ∧
      k = Sum.inr 4 := by
  have h := featurePrimaryIdeaInvolvesDivineEssence
  obtain ⟨k,kf,seen,adeq,other⟩ := featureProjectionFromThisAffection.2
  exact ⟨h.1,h.2.2.2.2.1,⟨rfl,rfl⟩,k,kf,seen,adeq,kf.1⟩


/-- Adding a contributor to a particular operation is conservative
for existence causes; it does not select a different formal source. -/
theorem featureExistenceCauseIff (c x : Nat) :
    featureBase.causes c (.existence x) ↔ occurrenceBase.causes c (.existence x) :=
  ⟨fun h => h.elim id False.elim,Or.inl⟩

theorem featureI28WithSameRank (w : featureBase.Case) (s : featureBase.FiniteOperativeState w) :
    ∃ run : Nat → featureBase.FiniteOperativeState w,
      run 0 = s ∧ ∀ i, featureBase.FiniteOperativePredecessor w (run (i+1)) (run i) ∧
        occurrenceRank (run i).val.1 < occurrenceRank (run (i+1)).val.1 ∧
        occurrenceAttribute (run (i+1)).val.1 = occurrenceAttribute s.val.1 := by
  obtain ⟨r,initial,chain⟩ := occurrenceI28 w s
  refine ⟨r,initial,?_⟩
  intro i
  obtain ⟨⟨ne,h,cause⟩,rank,sameAttr⟩ := chain i
  exact ⟨⟨ne,.inl h,cause⟩,rank,sameAttr⟩

theorem featureFiniteIdeaLaws : FiniteIdeaBridges featureEpisode :=
  ⟨occurrenceFiniteIdeaLaws.b09ActualSingularIdeaHasFiniteFormalMode,
    fun w i o p act existsCause opCause =>
      occurrenceFiniteIdeaLaws.b09PriorFiniteThoughtStateHasIdeaBearer w i o p act
        ((featureExistenceCauseIff _ _).mp existsCause) opCause⟩

theorem featureOccurrenceBridges : ObjectOccurrenceBridges featureEpisode := by
  constructor
  · exact occurrenceBridges.b09cComprehensiveIdeaCoversFormallyOperatingOccurrence
  · intro x o i occurrence
    obtain ⟨y,tag,cause⟩ := occurrenceBridges.b09cOccurrenceHasCausalTarget x o i occurrence
    exact ⟨y,tag,.inl cause⟩
  · intro x o i j p tag repr occ con cause
    have jx := existenceTag j x tag
    subst j
    obtain ⟨_,target,h⟩ := occurrenceBridges.b09cOccurrenceHasCausalTarget x o i repr
    exact occurrenceBridges.b09cCausalEdgeAndFormalPredecessorAlign x o i (.inl x) p tag repr occ
      (show occurrenceBase.causes x (occurrenceBase.ideatum i) from target.symm ▸ h)
      ((featureExistenceCauseIff _ _).mp cause)

def featureDerivation : EthicaPartII.DerivationBridges featureEpisode where
  followsInMind ps q h := ps = [(Sum.inr 4 : IdeaCoordinate)] ∧
    q = (Sum.inr 6 : IdeaCoordinate) ∧ h = (3 : Nat)
  followsQuaMind ps q h := ps = [(Sum.inr 4 : IdeaCoordinate)] ∧
    q = (Sum.inr 6 : IdeaCoordinate) ∧ h = (3 : Nat)
  b40ScopedDerivation _ _ _ d _ := d
  b40ConclusionRemainsInMind _ _ _ d := ⟨.inr (.inr (.inr (.inr d.2.1))),d.2.2⟩
  b40IntrinsicMarksPreserved _ _ _ d _ _ _ :=
    .inl ⟨fun wrong => Sum.noConfusion (d.2.1.symm.trans wrong),
      fun wrong => Sum.noConfusion (d.2.1.symm.trans wrong)⟩

def featureAffect : EthicaPartIII.Vocabulary featureEpisode where
  causallyContributes h e := featureBase.EffectFollowsFromNature h e ∨ e = Nat.succ (Nat.succ h)
  clearFromCauseAlone := featureBase.EffectFollowsFromNature
  effectIn e h := e = Nat.succ (Nat.succ h)
  isBodilyModificationOf e b := (e : Nat) = Nat.succ b
  ideaOfModification i e := featureBase.ideatum i = .existence e
  capacityAt x t := bif t then Nat.succ x else (x : Nat)
  supportsExercise e b := (e : Nat) = Nat.succ b
  impedesExercise _ _ := False
  bodilyChangeBetween _ l r := l ≠ r
  preservesTrace _ _ _ _ := False
  preservesImage _ _ _ _ := False

/-- A non-identity derivation between two adequacy-bearing essence
ideas in the actual mind, with an actual mental effect at the formal
conclusion mode and a passive effect kept distinct. This verifies
precursor constraints, not the full V.31 or V.42 bridges. -/
theorem featureActualMindDerivesAnotherEssenceAndActs :
    featureDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
    (Sum.inr 4 : IdeaCoordinate) ≠ Sum.inr 6 ∧
    featureBase.ideatum (Sum.inr 6) = .essence (6 : Nat) ∧
    featureEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) ∧
    featureEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) ∧
    featureEpisode.AdequateIdea (Sum.inr 4) ∧ featureEpisode.AdequateIdea (Sum.inr 6) ∧
    featureAffect.AdequateCause (3 : Nat) (featureEpisode.ideaMode (Sum.inr 6)) ∧
    featureAffect.Acts (3 : Nat) (featureEpisode.ideaMode (Sum.inr 6)) ∧
    featureAffect.Suffers (3 : Nat) (5 : Nat) := by
  have derive : featureDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) :=
    ⟨rfl,rfl,rfl⟩
  have seen4 : featureEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩
  have seen6 : featureEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) :=
    ⟨.inr (.inr (.inr (.inr rfl))),rfl⟩
  have adequate4 : featureEpisode.AdequateIdea (Sum.inr 4) :=
    fun _ _ => .inl ⟨fun wrong => Sum.noConfusion wrong,fun wrong => Sum.noConfusion wrong⟩
  have adequate6 : featureEpisode.AdequateIdea (Sum.inr 6) :=
    fun _ _ => .inl ⟨fun wrong => Sum.noConfusion wrong,fun wrong => Sum.noConfusion wrong⟩
  have action : featureBase.EffectFollowsFromNature (3 : Nat)
      (featureEpisode.ideaMode (Sum.inr 6)) := .inr ⟨rfl,.inl (.inr ⟨rfl,rfl⟩)⟩
  have adequateCause : featureAffect.AdequateCause (3 : Nat)
      (featureEpisode.ideaMode (Sum.inr 6)) := ⟨.inl action,action⟩
  have passive : featureAffect.Suffers (3 : Nat) (5 : Nat) := by
    refine ⟨.inl rfl,.inr rfl,?_⟩
    rintro (direct | finite)
    · exact (by decide : (3 : Nat) ≠ 0) direct.1
    · rcases finite.2 with old | next
      · rcases old with step | special
        · exact (by decide : (5 : Nat) ≠ 4) step.2
        · exact (by decide : (5 : Nat) ≠ 106) special.2
      · exact (by decide : (5 : Nat) ≠ 7) next.2
  exact ⟨derive,by decide,rfl,seen4,seen6,adequate4,adequate6,
    adequateCause,⟨action,adequateCause⟩,passive⟩

/-- The seed that emerges by projection is exactly the first input
of the derivation, and the same finite mind adequately causes its
distinct literal singular-essence conclusion. Divine recognition
under eternity and V.42 joy are separate remaining obligations. -/
theorem featureSameSeedAdequatelyCausesSingularConclusion :
    ∃ k q, featureNotion.isIdeaOfFeature k (featureDivineKnowledge.divineEssenceFeature (0 : Nat)) ∧
      featureEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧ featureEpisode.AdequateIdea k ∧
      featureDerivation.followsInMind [k] q (3 : Nat) ∧ k ≠ q ∧
      featureBase.ideatum q = .essence (6 : Nat) ∧ featureEpisode.AdequateIdea q ∧
      featureAffect.AdequateCause (3 : Nat) (featureEpisode.ideaMode q) := by
  obtain ⟨_,_,_,k,rep,seen,adequate,eq⟩ := featureConcreteDivineRoute
  subst k
  obtain ⟨step,ne,target,_,_,_,ad,cause,_,_⟩ := featureActualMindDerivesAnotherEssenceAndActs
  exact ⟨Sum.inr 4,Sum.inr 6,rep,seen,adequate,step,ne,target,ad,cause⟩

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.featureCore
#print axioms EthicaClosed.Audit.featureInteraction
#print axioms EthicaClosed.Audit.featureCommonToBodies
#print axioms EthicaClosed.Audit.featureProjectionFromThisAffection

#print axioms EthicaClosed.Audit.featureConcreteDivineRoute

#print axioms EthicaClosed.Audit.featureI28WithSameRank
#print axioms EthicaClosed.Audit.featureFiniteIdeaLaws
#print axioms EthicaClosed.Audit.featureOccurrenceBridges

#print axioms EthicaClosed.Audit.featureActualMindDerivesAnotherEssenceAndActs
#print axioms EthicaClosed.Audit.featureSameSeedAdequatelyCausesSingularConclusion
