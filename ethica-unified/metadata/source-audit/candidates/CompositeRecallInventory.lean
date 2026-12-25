import Ethica.Closed.CommonNotionScope
import Ethica.Closed.OrdinaryOrderIndependence
import Ethica.Closed.ExplanatoryAccessRepair
import Ethica.Closed.SelfAwarenessScope
import Ethica.Closed.UnionScope
import Ethica.Closed.ObservedEpisodeScope
import Ethica.Closed.ActualContributorFamily
import Ethica.Closed.OrderedBodyParts
import Ethica.Closed.SensedConstitution
import Ethica.Closed.DirectObjectUniqueness
import Ethica.Closed.ConstitutiveNecessity
import Ethica.Closed.CoherentIdeaPaths
import Ethica.Closed.CandidateNeutralFormalIdeas
import Ethica.I17I18Audit
import Ethica.Closed.ScopeOfComprehensiveIdea
import Ethica.I32I33Audit
import Ethica.Pure.OperativeOrderModelAudit
import Ethica.I26I27Audit
import Ethica.I25Audit
import Ethica.I24Audit
import Ethica.Pure.II10Audit
import Ethica.Closed.RationalSelfSatisfaction
import Ethica.Closed.ActiveFavor
import Ethica.Closed.BiasedEsteem
import Ethica.Closed.MixedUncertainty
import Ethica.Closed.GenerousReply
import Ethica.Closed.LocalPleasure
import Ethica.Closed.WholeBodyValence
import Ethica.Closed.DirectValence
import Ethica.Closed.CivicUsefulness
import Ethica.Closed.OrganizationalContinuity
import Ethica.Closed.RationalConcern
import Ethica.Closed.RationalAgreement
import Ethica.Closed.HighestCognition
import Ethica.Closed.ScopedRationalEffort
import Ethica.Closed.DesireByValence
import Ethica.Closed.ScopedDesireRival
import Ethica.Closed.ScopedAffectRegulation
import Ethica.Closed.ScopedBenefit
import Ethica.Closed.ScopedCommonGood
import Ethica.Closed.ScopedIntuitiveSeed
import Ethica.Closed.StructuralComposition
import Ethica.Closed.DivineSubjectScope
import Ethica.Closed.PracticalIndependence
import Ethica.Closed.AwarenessAndChoice
import Ethica.Closed.BodilyAptitude
import Ethica.Closed.OperativeCommonAttribute
import Ethica.Closed.TransferredAffects
import Ethica.Closed.AffectiveReversals
import Ethica.Closed.PassiveDisagreement
import Ethica.Closed.PracticalAgency
import Ethica.Closed.ReciprocalImages
import Ethica.Closed.PracticalImages
import Ethica.Closed.SocialResponses
import Ethica.Closed.CausalUnderstandingOfAffects
import Ethica.Closed.RememberedComparison
import Ethica.Closed.ModalComparativePresence
import Ethica.Closed.FeatureAttributeSeparation
import Ethica.Closed.CommonUnderstanding
import Ethica.Closed.DivineKnowledgeAndVolition
import Ethica.PartIII.Agency
import Ethica.Closed.TemporalImages
import Ethica.Closed.ConsciousEvaluation
import Ethica.Closed.FinitePassivity
import Ethica.Closed.AffectOrderAndDetachment
import Ethica.Closed.IntellectualLoveAspects
import Ethica.Closed.FeatureFreedomModel
import Ethica.Closed.TruthAndError
import Ethica.Closed.FiniteEpistemicScope
import Ethica.Closed.ReflectivePerception
import Ethica.PartII.II14
import Ethica.Closed.ConstitutivePerception
import Ethica.Closed.PartII
import Ethica.PartII.Core
import Ethica.PartII.BridgeAxioms

namespace EthicaClosed.Audit.CompositeRecall
open EthicaClosed.Audit
open EthicaPartI EthicaPartI.Audit EthicaPartII EthicaPartII.Audit

theorem featureExplicitNonDivineMode (x : Nat) (ne : x ≠ 0) : featureBase.Mode x :=
  ⟨(0 : Nat),⟨rfl,rfl⟩,ne,rfl⟩

theorem featureExtensionAssignments (x : Nat) (body : featureEpisode.particularExtension x) :
    featureBase.ofAttribute x (1 : Nat) := by
  rcases body with eq | chain
  · subst x; exact ⟨by decide,rfl⟩
  · refine ⟨?_,?_⟩
    · intro eq; subst x; exact (by decide : ¬ chainBodily 0) chain
    · change 1 = occurrenceAttribute x
      unfold occurrenceAttribute
      split
      · rfl
      · unfold chainAttribute
        rw [if_pos chain]

theorem featurePartIIPreliminaryCore : featureEpisode.CoreLaws := by
  refine ⟨episodeIICore.d2,(fun _ _ h => h.1),(fun _ _ _ _ _ _ no => no),episodeIICore.d6,
    episodeIICore.a1,episodeIICore.a2,?_,episodeIICore.a4,?_⟩
  · refine ⟨(fun a h hit => ⟨(Sum.inl 0 : IdeaCoordinate),.inl hit.2,hit.1,rfl⟩),
      (Sum.inl 0 : IdeaCoordinate),(1 : Nat),.inr rfl,?_⟩
    intro a hit
    exact (by decide : (1 : Nat) ≠ 3) hit.2
  · intro h x _ _ seen
    have hx : x = (4 : Nat) := seen.2
    subst x
    exact .inl featureOwnBody

theorem featurePartIIInitialBridges : EthicaPartII.BridgeAxioms featureEpisode := by
  constructor
  · intro h _ human _
    exact ⟨(3 : Nat),trivial,featureExplicitNonDivineMode 3 (by decide),⟨by decide,rfl⟩⟩
  · intro a x tx ax
    have eq : a = (2 : Nat) := ax.2.trans tx.2.symm
    exact ⟨eq,fun y ty => ⟨ty.1,eq.trans ty.2⟩⟩
  · intro h x a sensed
    have eq : x = (4 : Nat) := sensed.2.1
    subst x
    exact ⟨trivial,featureExplicitNonDivineMode 4 (by decide),.inr (.inl rfl)⟩
  · intro a x ex ax
    have one := featureExtensionAssignments x ex
    have eq : a = (1 : Nat) := ax.2.trans one.2.symm
    subst a
    exact ⟨rfl,featureExtensionAssignments⟩
  · intro g _ hg _ _ _
    exact ⟨(Sum.inl 0 : IdeaCoordinate),⟨rfl,hg.1.1⟩,hg.1.1,
      featureExplicitNonDivineMode 203 (by decide)⟩
  · intro _ _ _; exact ⟨(1 : Nat),rfl,trivial⟩
  · intro g i a hg _ _ _ _ x
    constructor
    · intro _
      by_cases xz : x = (0 : Nat)
      · exact .inl (xz.trans hg.1.1.symm)
      · exact .inr ⟨xz,hg.1.1,xz⟩
    · intro _; trivial
  · intro _ i j _ hi hj _
    exact hi.1.trans hj.1.symm
  · intro i _
    have thought := occurrenceIdeaHasThoughtAttribute i
    exact ⟨featureExplicitNonDivineMode (featureEpisode.ideaMode i) thought.1,thought⟩
  · intro _ _ h; exact h
  · intro x a xa _ b different xb
    exact different (xb.2.trans xa.2.symm)
  · intro g a x hg _ xa _
    exact ⟨hg.1.1,x,rfl,xa⟩
  · rintro g a x ⟨_,y,eq,own⟩
    have equal : x = y := EthicaTarget.existence.inj eq
    subst y
    exact own
  · intro c t i j ri rj h
    have eq := existenceTag i c ri
    subst i
    change featureBase.causes c (featureBase.ideatum j)
    exact rj.symm ▸ h
  · intro c t i j ri rj h
    have eq := existenceTag i c ri
    subst i
    change featureBase.causes c (featureBase.ideatum j) at h
    exact rj ▸ h

/-- The new actual bodily edge 4 -> 8 is missing from the through
relation inherited unchanged from the old x+1 model. Thus the
complete Part I bridge record cannot inhabit this fixed pilot. -/
theorem featureFixedBaseCannotRealizeIThroughI15 :
    ¬ BridgesThroughI15 featureBase := by
  intro registry
  have included : featureBase.includesInKnowledge (.existence (8 : Nat)) (4 : Nat) :=
    (featureCore.property.a4 (4 : Nat) (.existence (8 : Nat)) featureParallelEdgesRemainActual.2.1).2
  have impossible := registry.b03InclusionOnExistenceTarget (4 : Nat) (8 : Nat) (by change (4 : Nat) ≠ 8; decide) included
  change ((8 : Nat) ≠ 0 ∧ 4 = 0) ∨ (3 ≤ 8 ∧ (4 = 8 + 1 ∨ 8 = 4 ∧ 6 ≤ 4 ∧ 4 ≤ 9)) at impossible
  omega

theorem featureFixedBaseCannotRealizeAllIBridges :
    ¬ EthicaPartI.BridgeAxioms featureBase :=
  fun registry => featureFixedBaseCannotRealizeIThroughI15 registry.toBridgesThroughI15

/-- Extra constitutive causes of the actual body; these are not
extra temporal predecessors of the formal mode of its idea. -/
def extraBodyConstituents (c : Nat) : EthicaTarget Nat Bool → Prop
  | .existence b => b = 4 ∧ (c = 112 ∨ c = 116)
  | .operation b o => b = 4 ∧ o = true ∧ (c = 4 ∨ c = 120)
  | _ => False

abbrev featureConceptualEdgeBase : EthicaPartI := { featureBase with
  existsAtTime := fun w t (x : Nat) => featureBase.existsAtTime w t x ∨ x = 4 ∨ x = 8
  causes := fun c t => featureBase.causes c t ∨ extraBodyConstituents c t
  includesInKnowledge := fun t c => featureBase.includesInKnowledge t c ∨ extraBodyConstituents c t
  dependsForKnowledge := fun t c => featureBase.dependsForKnowledge t c ∨ extraBodyConstituents c t
  through := fun x c => featureBase.through x c ∨
    (c ≠ x ∧ (featureBase.causes c (.existence x) ∨ extraBodyConstituents c (.existence x))) }

theorem compositeExistingEdges (c : Nat) (t : EthicaTarget Nat Bool) :
    featureBase.causes c t → featureConceptualEdgeBase.causes c t :=
  Or.inl

theorem compositeFormalExistenceOnly (c : Nat) (i : IdeaCoordinate) :
    featureConceptualEdgeBase.causes c (.existence (featureEpisode.ideaMode i)) →
    featureBase.causes c (.existence (featureEpisode.ideaMode i)) := by
  rintro (old | extra)
  · exact old
  · have attr := (occurrenceIdeaHasThoughtAttribute i).2
    have wrong : (2 : Nat) = 1 := attr.trans
      (congrArg occurrenceAttribute (show occurrenceMode i = 4 from extra.1))
    contradiction

def featureConceptualEdgeCore : EthicaPartI.CoreModel := by
  let old := featureCore.property
  refine ⟨featureConceptualEdgeBase,old.d1,old.d2Cross,?_,?_,old.a1,?_,⟨fun _ _ _ _ => trivial,fun _ _ absent =>
      (absent ⟨(0 : Nat),.inl (.inl (.inl rfl)),rfl⟩).elim⟩,
    (fun _ _ edge => ⟨edge,edge⟩),(fun _ _ no => (no trivial).elim),old.a6,old.a7⟩
  · intro x
    constructor
    · intro self
      have zero : x = (0 : Nat) := self
      subst x
      rintro ⟨c,ne,out | edge⟩
      · exact ((old.d3 (0 : Nat)).mp rfl) ⟨c,ne,out⟩
      · rcases edge.2 with oldEdge | added
        · rcases (featureExistenceCauseIff c 0).mp oldEdge with cz | finite
          · exact ne cz
          · exact (by decide : ¬ 3 ≤ (0 : Nat)) finite.1
        · exact (by decide : (0 : Nat) ≠ 4) added.1
    · intro none
      apply (old.d3 x).mpr
      rintro ⟨y,ne,edge⟩
      exact none ⟨y,ne,.inl edge⟩
  · intro x
    constructor
    · intro mode
      obtain ⟨y,ne,here,conceived⟩ := (old.d5 x).mp mode
      exact ⟨y,ne,here,.inl conceived⟩
    · rintro ⟨y,_,here,_⟩
      exact featureExplicitNonDivineMode x here.1
  · intro x no
    apply old.a2 x
    intro h
    obtain ⟨y,ne,edge⟩ := h
    exact no ⟨y,ne,.inl edge⟩

theorem featureConceptualEdgesSupplyI03AndI06c :
    (∀ c x, c ≠ x → featureConceptualEdgeBase.includesInKnowledge (.existence x) c →
      featureConceptualEdgeBase.through x c) ∧
    (∀ c x, c ≠ x → featureConceptualEdgeBase.dependsForKnowledge (.existence x) c →
      featureConceptualEdgeBase.through x c) :=
  ⟨fun _ _ ne inc => .inr ⟨ne,inc⟩,fun _ _ ne dep => .inr ⟨ne,dep⟩⟩

theorem featureRepairNewFiniteConceptualEdgesRespectAttribute (x c : Nat)
    (cNonDivine : c ≠ 0) (edge : c ≠ x ∧ featureBase.causes c (.existence x)) :
    occurrenceAttribute c = occurrenceAttribute x :=
  featureExistenceEdgeRespectsAssignedAttribute cNonDivine edge.2

/-- Reindex the unchanged Part II data along the single readjusted
Part I vocabulary; the field types depend only on the unchanged carriers. -/
def featureConceptualEdgeEpisode : EthicaPartII.Vocabulary featureConceptualEdgeBase where
  IntrinsicCase := featureEpisode.IntrinsicCase
  intrinsicCaseAdmissible := featureEpisode.intrinsicCaseAdmissible
  intrinsicExists := featureEpisode.intrinsicExists
  intrinsicConceptAvailable := featureEpisode.intrinsicConceptAvailable
  extendsAttribute := featureEpisode.extendsAttribute
  human := featureEpisode.human
  mind := featureEpisode.mind
  thinks := featureEpisode.thinks
  formsConcept := featureEpisode.formsConcept
  conceptFollowsThinking := featureEpisode.conceptFollowsThinking
  mindActsInConcept := featureEpisode.mindActsInConcept
  seeminglyReceivesFromIdeatum := featureEpisode.seeminglyReceivesFromIdeatum
  genuineIntrinsicIdeaMark := featureEpisode.genuineIntrinsicIdeaMark
  hasIntrinsicIdeaMark := featureEpisode.hasIntrinsicIdeaMark
  timeNoLater := featureEpisode.timeNoLater
  intrinsicNatureFixesDurationEnd := featureEpisode.intrinsicNatureFixesDurationEnd
  causesExistenceAlsoFixesDurationEnd := featureEpisode.causesExistenceAlsoFixesDurationEnd
  morePerfection := featureEpisode.morePerfection
  jointlyProduces := featureEpisode.jointlyProduces
  nonIdeaThoughtOf := featureEpisode.nonIdeaThoughtOf
  affectionOfMind := featureEpisode.affectionOfMind
  affectIdeatum := featureEpisode.affectIdeatum
  ideaHeldBy := featureEpisode.ideaHeldBy
  sensedAffection := featureEpisode.sensedAffection
  sensesOrPerceives := featureEpisode.sensesOrPerceives
  particularThought := featureEpisode.particularThought
  particularExtension := featureEpisode.particularExtension
  ideaMode := featureEpisode.ideaMode
  comprehensiveIdeaOf := featureEpisode.comprehensiveIdeaOf
  comprehensiveContent := featureEpisode.comprehensiveContent
  conceptInvolvesAttribute := featureEpisode.conceptInvolvesAttribute
  formalEssenceInAttribute := featureEpisode.formalEssenceInAttribute
  objectiveIncludedIn := featureEpisode.objectiveIncludedIn
  ideaRepresentsTemporalExistence := featureEpisode.ideaRepresentsTemporalExistence
  ideaConnection i j := match (show IdeaCoordinate from i) with
    | .inl c => featureConceptualEdgeBase.causes c (featureConceptualEdgeBase.ideatum j)
    | .inr _ => False
  objectOccurrence := featureEpisode.objectOccurrence
  occurrenceRepresentedBy := featureEpisode.occurrenceRepresentedBy
  primaryIdeaFor := featureEpisode.primaryIdeaFor
  partOfInfiniteIntellect := featureEpisode.partOfInfiniteIntellect
  divineIdeaQuaMind i h := featureEpisode.divineIdeaQuaMind i h ∨
    ((i = (Sum.inl 219 : IdeaCoordinate) ∨ i = (Sum.inl 106 : IdeaCoordinate)) ∧ h = (3 : Nat))
  perceivesOccurrenceIdea h i := featureEpisode.perceivesOccurrenceIdea h i ∨
    ((i = (Sum.inl 219 : IdeaCoordinate) ∨ i = (Sum.inl 106 : IdeaCoordinate)) ∧ h = (3 : Nat))
  directMindObject := featureEpisode.directMindObject
  humanComposedOf := featureEpisode.humanComposedOf
  formalCauseAsAttribute := featureEpisode.formalCauseAsAttribute

theorem featureRepairedPartIICore : featureConceptualEdgeEpisode.CoreLaws :=
  ⟨featurePartIIPreliminaryCore.d2,
   featurePartIIPreliminaryCore.d3,
   (fun _ _ _ _ _ _ no => no),
   featurePartIIPreliminaryCore.d6,
   featurePartIIPreliminaryCore.a1,
   featurePartIIPreliminaryCore.a2,
   featurePartIIPreliminaryCore.a3,
   featurePartIIPreliminaryCore.a4,
   featurePartIIPreliminaryCore.a5⟩

theorem featureRepairedPartIIInitialBridges :
    EthicaPartII.BridgeAxioms featureConceptualEdgeEpisode :=
  ⟨featurePartIIInitialBridges.b01ThinkingHasAModalWitness,
   featurePartIIInitialBridges.b01DifferentThoughtsShareAttribute,
   featurePartIIInitialBridges.b02SensedBodyHasAModalWitness,
   featurePartIIInitialBridges.b02DifferentExtendedModesShareAttribute,
   featurePartIIInitialBridges.b03ThoughtAndNatureConsequencesYieldComprehensiveCandidate,
   featurePartIIInitialBridges.b04ComprehensiveIdeaInActualIntellect,
   (by
      intro g _ _ hg _ _ _ _ y
      constructor
      · intro _
        by_cases yz : y = (0 : Nat)
        · exact .inl (yz.trans hg.1.1.symm)
        · exact .inr ⟨yz,hg.1.1,yz⟩
      · intro _; trivial),
   featurePartIIInitialBridges.b04SameComprehensiveContentSeparatesIdeaTokens,
   featurePartIIInitialBridges.b05ActualFormalIdeaIsAParticularThought,
   featurePartIIInitialBridges.b06AssignedAttributeCorrespondsToConcept,
   featurePartIIInitialBridges.b06SelfConceivedAttributeExcludesOtherAttributeFromMode,
   (fun g a x hg _ xa _ => ⟨hg.1.1,x,rfl,xa⟩),
   featurePartIIInitialBridges.b06AttributedCauseControlsAttributeOfConcept,
   (by
     intro c t i j ri rj linked
     have eq := existenceTag i c ri
     subst i
     change featureConceptualEdgeBase.causes c (featureConceptualEdgeBase.ideatum j)
     exact rj.symm ▸ linked),
   (by
     intro c t i j ri rj linked
     have eq := existenceTag i c ri
     subst i
     change featureConceptualEdgeBase.causes c (featureConceptualEdgeBase.ideatum j) at linked
     exact rj ▸ linked)⟩

theorem featureThoughtClassification (x : Nat) (act : featureConceptualEdgeBase.ActOfThought x) :
    featureConceptualEdgeBase.Mode x ∧ featureConceptualEdgeBase.ofAttribute x (2 : Nat) := by
  change x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 104 ∨ x = 106 at act
  rcases act with rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨featureExplicitNonDivineMode _ (by decide),⟨by decide,rfl⟩⟩

theorem featureRepairedI31BridgeFields :
    (∀ x, featureConceptualEdgeBase.Exists x → featureConceptualEdgeBase.ActOfThought x →
      featureConceptualEdgeBase.Mode x) ∧
    (∀ g x, featureConceptualEdgeBase.God g → featureConceptualEdgeBase.Exists x →
      featureConceptualEdgeBase.ActOfThought x → featureConceptualEdgeBase.Mode x →
      featureConceptualEdgeBase.ConceivedThroughGod g x →
      ∃ a, featureConceptualEdgeBase.AttributeOf a g ∧ featureConceptualEdgeBase.thoughtAttribute a ∧
        featureConceptualEdgeBase.ofAttribute x a) :=
  ⟨fun x _ act => (featureThoughtClassification x act).1,
    fun _ x god _ act _ _ => ⟨(2 : Nat),god.1.1,rfl,(featureThoughtClassification x act).2⟩⟩

theorem featureRepairedI28WithSameRank (w : featureConceptualEdgeBase.Case)
    (s : featureConceptualEdgeBase.FiniteOperativeState w) :
    ∃ run : Nat → featureConceptualEdgeBase.FiniteOperativeState w,
      run 0 = s ∧ ∀ i, featureConceptualEdgeBase.FiniteOperativePredecessor w (run (i+1)) (run i) ∧
        occurrenceRank (run i).val.1 < occurrenceRank (run (i+1)).val.1 ∧
        occurrenceAttribute (run (i+1)).val.1 = occurrenceAttribute s.val.1 :=
by
  obtain ⟨run,atZero,steps⟩ := featureI28WithSameRank w s
  refine ⟨run,atZero,fun i => ?_⟩
  obtain ⟨⟨ne,edge,determines⟩,r,own⟩ := steps i
  exact ⟨⟨ne,.inl edge,determines⟩,r,own⟩

theorem featureThroughI15 : BridgesThroughI15 featureConceptualEdgeBase where
  b01KeepsSameBearer := fun _ _ _ aff _ => ⟨fun eq => aff.1 (eq ▸ aff.2),aff,.inl (.inl aff)⟩
  b02CommonNeedsOutsideConcept := fun _ _ sx sy disj _ => (disj ⟨(0 : Nat),sx.1,sy.1⟩).elim
  b03InclusionOnExistenceTarget := featureConceptualEdgesSupplyI03AndI06c.1
  b04SelfInherenceIsSelfConception := by exact taggedExtended.property.b04SelfInherenceIsSelfConception
  b04OtherInherenceYieldsAConception := fun _ y _ ne here => ⟨y,ne,here,.inl (.inl here)⟩
  b04ProfilesSeparate := by exact taggedExtended.property.b04ProfilesSeparate
  b05SharedAttributeMatchesProfiles := by exact taggedExtended.property.b05SharedAttributeMatchesProfiles
  b05TrueSubstanceIdea := by exact taggedExtended.property.b05TrueSubstanceIdea
  b05AffectionContrastRequiresReversePriority := by
    intro x y sx sy contrast _ _ _ _
    exfalso
    have eq : x = y := sx.1.trans sy.1.symm
    subst y
    rcases contrast with ⟨_,_,_,h | h⟩ <;> exact h.2 h.1
  b06ProductionMakesEndpointsActual := by exact taggedExtended.property.b06ProductionMakesEndpointsActual
  b06ProductionIsExistenceCause := fun _ _ h => .inl (.inl (.inl h.1))
  b07ExistenceCauseCoverage := fun _ _ => ⟨(0 : Nat),.inl (.inl (.inl rfl))⟩
  b07ForeignExistenceCauseIsProduction := by
    intro c x sx ne edge
    rcases edge with old | added
    · rcases (featureExistenceCauseIff c x).mp old with root | finite
      · exact (ne (root.trans sx.1.symm)).elim
      · have hx : (x : Nat) = (0 : Nat) := sx.1
        have bad : (3 : Nat) ≤ x := finite.1
        exact ((by decide : ¬ (3 : Nat) ≤ 0) (hx ▸ bad)).elim
    · exact ((by decide : (0 : Nat) ≠ 4) (sx.1.symm.trans added.1)).elim
  b06cKnowledgeDependenceOnExistenceTarget := featureConceptualEdgesSupplyI03AndI06c.2
  b08SubstantialEssenceIsActual := by exact taggedExtended.property.b08SubstantialEssenceIsActual
  b08SameKindLimiterIsSubstantial := by exact taggedExtended.property.b08SameKindLimiterIsSubstantial
  b08SameKindLimiterSharesAttribute := by exact taggedExtended.property.b08SameKindLimiterSharesAttribute
  b09CardinalComparison := by exact taggedExtended.property.b09CardinalComparison
  b09RealityRespectsAttributeEmbedding := by exact taggedExtended.property.b09RealityRespectsAttributeEmbedding
  b10AttributeDependenceDescends := fun _ _ _ _ _ _ h => h.elim
  b11GodCandidate := by exact taggedExtended.property.b11GodCandidate
  b11MissingCaseMakesConceivable := by exact taggedExtended.property.b11MissingCaseMakesConceivable
  b11aNonexistenceHasReason := by exact taggedExtended.property.b11aNonexistenceHasReason
  b11aInternalObstacleExcludesIntrinsicExistence := by exact taggedExtended.property.b11aInternalObstacleExcludesIntrinsicExistence
  b11aExternalBlockerIsSubstantialAndPresent := by exact taggedExtended.property.b11aExternalBlockerIsSubstantialAndPresent
  b11aExternalBlockerSharesFeature := by exact taggedExtended.property.b11aExternalBlockerSharesFeature
  b11bSomethingActuallyExists := by exact taggedExtended.property.b11bSomethingActuallyExists
  b11bSubstantialEssenceAcrossCases := by exact taggedExtended.property.b11bSubstantialEssenceAcrossCases
  b11bLackOfNecessityLowersPower := by exact taggedExtended.property.b11bLackOfNecessityLowersPower
  b11bNonGodCannotOutpowerGod := by exact taggedExtended.property.b11bNonGodCannotOutpowerGod
  b12ConceivedDivisionYieldsSplit := by exact taggedExtended.property.b12ConceivedDivisionYieldsSplit
  b12RetentionUniform := by exact taggedExtended.property.b12RetentionUniform
  b12RetentionYieldsSubstantialPart := by exact taggedExtended.property.b12RetentionYieldsSubstantialPart
  b12RetainingInfSelfCausedPartsConstituted := by exact taggedExtended.property.b12RetainingInfSelfCausedPartsConstituted
  b12IndependentOfPartAllowsSeparation := fun _ _ _ part _ _ => part.elim
  b12DivisionCannotOmitAComponent := fun _ _ _ split => split.2.2.2.1.elim
  b12NonretainingSplitHasEqualRefinement := by exact taggedExtended.property.b12NonretainingSplitHasEqualRefinement
  b12EqualSplitThatLosesNatureDestroysWhole := by exact taggedExtended.property.b12EqualSplitThatLosesNatureDestroysWhole
  b13ActualCaseAdmissible := by exact taggedExtended.property.b13ActualCaseAdmissible
  b13RetainedAbsoluteNatureSharesAnAttribute := by exact taggedExtended.property.b13RetainedAbsoluteNatureSharesAnAttribute
  b13EachDivisibleSubstanceHasTrueDivisionAttribute := by exact taggedExtended.property.b13EachDivisibleSubstanceHasTrueDivisionAttribute
  b13ScholSubstantialProperPartFinite := by exact taggedExtended.property.b13ScholSubstantialProperPartFinite
  b14AnyActualSubstanceHasAffirmativeAttribute := by exact taggedExtended.property.b14AnyActualSubstanceHasAffirmativeAttribute
  b14SubstanceConceptionHasSubstantialBearer := by exact taggedExtended.property.b14SubstanceConceptionHasSubstantialBearer
  b14c2SubstantialBodyOrThoughtRepresentsAnAttribute := fun _ _ sx _ => ⟨(0 : Nat),sx.1,sx.1,rfl⟩
  b14c2ModalBodyOrThoughtIsUnderABearerAttribute := fun x _ _ _ aff _ => ⟨occurrenceAttribute x,aff.2,aff.1,rfl⟩
  bD1CauseCoordinate := by
    intro x sx
    have eq : x = (0 : Nat) := sx.1
    subst x
    exact ⟨fun _ => rfl,fun _ => .inl (.inl (.inl rfl))⟩

private theorem stableFeatureBound {x : Nat} (s : featureConceptualEdgeBase.StableInfiniteEffect x) :
    x < 3 :=
  by
    by_cases small : x < 3
    · exact small
    · obtain ⟨k,fin⟩ := (taggedFinite x (Nat.le_of_not_gt small)).2.2
      exact (s.1 k fin).elim

private theorem stableFeatureOne : featureConceptualEdgeBase.StableInfiniteEffect (1 : Nat) := by
  refine ⟨?_,fun _ _ _ => .inl (.inl (by decide)),fun _ _ => trivial⟩
  rintro _ ⟨_,_,same,_⟩
  exact (by decide : ¬ (3 : Nat) ≤ 1) same.1

private theorem featureNextLarge {x : Nat} (low : 3 ≤ x) : 3 ≤ occurrenceNext x := by
  have rank := occurrenceNextIncreasesRank x
  by_cases small : occurrenceNext x < 3
  · have nx8 : occurrenceNext x ≠ 8 := by omega
    have p : occurrenceRank (occurrenceNext x) = occurrenceNext x := if_neg nx8
    rw [p] at rank
    have r3 : 3 ≤ occurrenceRank x := by unfold occurrenceRank; split <;> omega
    omega
  · omega

theorem featureFullIBridges : EthicaPartI.BridgeAxioms featureConceptualEdgeBase where
  toBridgesThroughI15 := featureThroughI15
  b16EachIntelligibleThingFollowsDefinition := by exact taggedExtended.property.b16EachIntelligibleThingFollowsDefinition
  b16DefinitionsHaveNaturalConsequences := by exact taggedExtended.property.b16DefinitionsHaveNaturalConsequences
  b16AttributesHaveDistinctIntelligibleConsequences := by exact taggedExtended.property.b16AttributesHaveDistinctIntelligibleConsequences
  b16c1NecessityIsEfficientProduction := fun _ _ _ _ h => .inl (.inl (.inl h.1))
  b17ExternalDeterminerIsOutsideGod := by
    intro g _ hg _ fixed
    have gz : (g : Nat) = (0 : Nat) := hg.1.1
    have lower : (3 : Nat) ≤ g := fixed.1
    exact ((by decide : ¬ (3 : Nat) ≤ 0) (gz ▸ lower)).elim
  b17NaturalConsequencesAndUnforcedAction := fun _ hg _ _ => hg.1.1
  b17c1AlienIncitementIsExternalDetermination := fun _ _ _ same nonPerf => (nonPerf same).elim
  b17c2SubstantialSelfCauseSuffices := by exact taggedExtended.property.b17c2SubstantialSelfCauseSuffices
  b17c2IntrinsicSufficiencyIsSubstantial := by exact taggedExtended.property.b17c2IntrinsicSufficiencyIsSubstantial
  b18ActualEffectInIntellectScope := by exact taggedExtended.property.b18ActualEffectInIntellectScope
  b19SubstantialEssenceEntailsExistenceInDefinition := by exact taggedExtended.property.b19SubstantialEssenceEntailsExistenceInDefinition
  b19ConstitutiveAttributeInheritsDefinitionalEternity := by exact taggedExtended.property.b19ConstitutiveAttributeInheritsDefinitionalEternity
  b20AttributeGroundConstitutesEssence := by exact taggedExtended.property.b20AttributeGroundConstitutesEssence
  b20DefinitionalEternityMakesGroundConstitutiveOfExistence := by exact taggedExtended.property.b20DefinitionalEternityMakesGroundConstitutiveOfExistence
  b20c1EternalExistenceMakesItsAspectEternallyTrue := by exact taggedExtended.property.b20c1EternalExistenceMakesItsAspectEternallyTrue
  b20c2EternalTruthHoldsInAdmissibleCases := by exact taggedExtended.property.b20c2EternalTruthHoldsInAdmissibleCases
  b20c2GroundTruthCoordinatesAttributeExpression := by exact taggedExtended.property.b20c2GroundTruthCoordinatesAttributeExpression
  b21ConsequenceUniformInViews := fun _ _ _ _ _ _ _ _ _ _ => trivial
  b21FiniteLimiterSuppliesAlternativeView := by
    intro g a b x k y _ _ edge stable _ _ lim
    change Nat at x
    have low : 3 ≤ (x : Nat) := lim.1
    cases b with
    | none =>
      have eq : (x : Nat) = (1 : Nat) := edge
      omega
    | some p =>
      rcases edge.2 with step | finite
      · have eq : (x : Nat) = (2 : Nat) := step.2
        omega
      · have small := stableFeatureBound (stable p rfl)
        have big := featureNextLarge finite.1
        have eq : (p : Nat) = occurrenceNext x := finite.2
        omega
  b21LimitingViewDoesNotConstituteEffect := by exact taggedExtended.property.b21LimitingViewDoesNotConstituteEffect
  b21AttributePresentAtAllTimes := by exact taggedExtended.property.b21AttributePresentAtAllTimes
  b21ConsequencePresentWheneverBaseIs := by
    intro g a b x _ _ edge w _ t h
    cases b with
    | none =>
      have eq : x = (1 : Nat) := edge
      exact .inl (.inl (eq.symm ▸ (by decide : (1 : Nat) < 3)))
    | some p =>
      rcases edge.2 with step | finite
      · have eq : x = (2 : Nat) := step.2
        exact .inl (.inl (eq.symm ▸ (by decide : (2 : Nat) < 3)))
      · have eq : (p : Nat) = occurrenceNext x := finite.2
        rcases h.2 with (small | time) | four | eight
        · have big := featureNextLarge finite.1
          have small' : (3 : Nat) > p := small
          omega
        · exact .inl (.inr time)
        · have nx : occurrenceNext x = 4 := eq.symm.trans four
          unfold occurrenceNext at nx
          split at nx
          · rename_i hx
            exact .inr (.inr hx)
          · unfold chainNext at nx
            split at nx <;> try contradiction
            split at nx <;> try contradiction
            have low : (3 : Nat) ≤ x := finite.1
            omega
        · have nx : occurrenceNext x = 8 := eq.symm.trans eight
          unfold occurrenceNext at nx
          split at nx <;> try contradiction
          unfold chainNext at nx
          split at nx <;> try contradiction
          split at nx <;> try contradiction
          have low : (3 : Nat) ≤ x := finite.1
          omega
  b21UnboundedDurationSupportsCaseExistence := fun _ _ _ _ => trivial
  b23StableModeHasExplanatoryAttribute := by
    intro g x hg mode _ _ _
    obtain ⟨_,_,nz,_⟩ := mode
    exact ⟨occurrenceAttribute x,hg.1.1,nz,rfl⟩
  b23ExplanatoryAttributeHasLocalSource := by
    intro g a x _ _ _ own stable
    change Nat at x
    have small := stableFeatureBound stable
    have nz : (x : Nat) ≠ 0 := own.1
    by_cases one : x = (1 : Nat)
    · exact .inl one
    · have one' : (x : Nat) ≠ 1 := one
      have two : (x : Nat) = 2 := by omega
      subst x
      exact .inr ⟨(1 : Nat),⟨by decide,own.2⟩,stableFeatureOne,.inl ⟨rfl,rfl⟩⟩
  b23PredecessorsWellFounded := by
    intro _ _ _ _
    apply Subrelation.wf (r := fun p x : Nat => p < x) ?_ Nat.lt_wfRel.wf
    intro p x edge
    rcases edge.2.2 with step | finite
    · have py : p = 1 := step.1
      have xy : x = 2 := step.2
      omega
    · have small := stableFeatureBound edge.2.1
      have large := featureNextLarge finite.1
      have eq : p = occurrenceNext x := finite.2
      omega
  b23CompositionPreservesAttributeGrounding := by
    intro a r p x _ stable _ e1 e2
    change Nat at p
    have small := stableFeatureBound stable
    rcases e1 with e | earlier
    · have two : (p : Nat) = 2 := e.2
      rcases e2 with e | later
      · have one : (p : Nat) = 1 := e.1
        omega
      · have big := featureNextLarge later.1
        have eq : (p : Nat) = occurrenceNext x := later.2
        omega
    · have big : (3 : Nat) ≤ p := earlier.1
      omega
  b24SelfCausedThingIsSubstantial := by exact taggedExtended.property.b24SelfCausedThingIsSubstantial
  b24cIntrinsicDurationEntailsIntrinsicExistence := by exact taggedExtended.property.b24cIntrinsicDurationEntailsIntrinsicExistence
  b24cUltimateConservationExists := by exact taggedExtended.property.b24cUltimateConservationExists
  b24cUltimateSustainerIsIntrinsic := by exact taggedExtended.property.b24cUltimateSustainerIsIntrinsic
  b24cUltimateSustainerCausesDuration := fun _ _ h => .inl (.inl (.inl h))
  b25AbsenceOfEssenceCauseAllowsConceptionWithout := fun _ _ hg _ no _ => no (.inl (.inl (.inl hg.1.1)))
  b25ScholNaturalConsequenceIncludesEssenceCause := fun _ _ hg _ _ => .inl (.inl (.inl hg.1.1))
  b25cModalAffectionHasDeterminateAttribute := fun _ x hg aff => ⟨occurrenceAttribute x,hg.1.1,⟨aff.1,rfl⟩,⟨aff.1,rfl⟩⟩
  b26DeterminationHasPositiveGround := by exact taggedExtended.property.b26DeterminationHasPositiveGround
  b26GroundCausesTransferToDetermination := fun _ _ _ _ hg _ _ _ _ => .inl hg.1.1
  b27DivineDeterminationIsOperative := fun _ _ _ _ hg _ _ => ⟨.inl (.inl (.inl hg.1.1)),hg.1.1⟩
  b28ActualFiniteDivineEffectIsProduced := by
    intro g x hg finite _
    have hx : (3 : Nat) ≤ x := finite.2.1
    exact ⟨hg.1.1,fun eq => (by decide : ¬ (3 : Nat) ≤ 0) (eq ▸ hx)⟩
  b28FiniteModeExplanatoryCases := by
    intro g w a x o hg hw ha aff xa finite _ _
    have low : (3 : Nat) ≤ x := finite.2.1
    have higher := occurrenceNextIncreasesRank x
    have pos : occurrenceNext x ≠ 0 := by
      intro zero
      rw [zero] at higher
      change occurrenceRank x < 0 at higher
      omega
    exact .inr ⟨occurrenceNext x,⟨pos,xa.2.trans (occurrenceNextPreservesAttribute low).symm⟩,
      .inr ⟨low,rfl⟩,.inr (taggedFinite _ (by
        cases Nat.lt_or_ge (occurrenceNext x) 3 with
        | inl small =>
          have rank := occurrenceNextIncreasesRank x
          have nx8 : occurrenceNext x ≠ 8 := by omega
          have p : occurrenceRank (occurrenceNext x) = occurrenceNext x := if_neg nx8
          rw [p] at rank
          have r3 : 3 ≤ occurrenceRank x := by unfold occurrenceRank; split <;> omega
          omega
        | inr big => exact big))⟩
  b28FiniteModifierDeterminesBoth := by
    intro a w p x o _ pf xf _ edge
    have lower : (3 : Nat) ≤ x := xf.2.1
    rcases edge with small | finite
    · have hx : (x : Nat) = (2 : Nat) := small.2
      omega
    · have eq : p = occurrenceNext x := finite.2
      have ne : p ≠ x := by
        intro same
        have loop := same.symm.trans eq
        have strict := occurrenceNextIncreasesRank x
        exact (Nat.ne_of_lt strict) (congrArg occurrenceRank loop)
      exact ⟨ne,.inl (.inl (.inr finite)),.inr finite,false,trivial⟩
  b29ActualNonGodIsProduced := fun _ _ hg _ ne _ => ⟨hg.1.1,fun zero => ne (zero.trans hg.1.1.symm)⟩
  b29ConservationFixesExistenceGivenSameOrder := fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl
  b30IntellectHasTrueIdeas := by exact taggedExtended.property.b30IntellectHasTrueIdeas
  b30AgreementMakesObjectActual := by exact taggedExtended.property.b30AgreementMakesObjectActual
  b30IdeaInIntellectOccupiesTheObjectAttribute := fun _ _ _ _ _ _ => trivial
  b31ActOfThoughtIsMode := featureRepairedI31BridgeFields.1
  b31ActIsUnderThoughtAttribute := featureRepairedI31BridgeFields.2
  b32VolitionsFiniteOrStable := by
    intro x _ isVolition
    have eq : x = (2 : Nat) := isVolition
    subst x
    refine .inr ⟨?_,fun _ _ _ => .inl (.inl (by decide)),fun _ _ => trivial⟩
    rintro _ ⟨_,_,same,_⟩
    exact (by decide : ¬ (3 : Nat) ≤ 2) same.1
  b32VolitionRouteUsesThought := by intro a x vol own _; have eq : x = (2 : Nat) := vol; subst x; exact own.2
  b32InfiniteVolitionHasDeterminerThroughThought := fun _ _ _ _ hg _ _ _ _ => ⟨.inl (.inl (.inl hg.1.1)),.inl hg.1.1⟩
  b32ExternalCauseExcludesIntrinsicSufficiency := by
    intro c x o ne cause _ own
    rcases cause with old | added
    · rcases (featureExistenceCauseIff c x).mp old with god | finite
      · exact ne (god.trans own.symm)
      · have eq : (x : Nat) = (0 : Nat) := own
        have lower : (3 : Nat) ≤ x := finite.1
        exact (by decide : ¬ (3 : Nat) ≤ 0) (eq ▸ lower)
    · exact (by decide : (0 : Nat) ≠ 4) (own.symm.trans added.1)
  b33VariantOrderRequiresDifferentGod := by exact taggedExtended.property.b33VariantOrderRequiresDifferentGod
  b34AspectProfilesSeparate := by exact taggedExtended.property.b34AspectProfilesSeparate
  b34PowerProfile := by
    intro g hg _ x
    constructor
    · intro _
      by_cases eq : x = (0 : Nat)
      · exact .inl (eq.trans hg.1.1.symm)
      · exact .inr ⟨eq,.inl (.inl (.inl hg.1.1))⟩
    · intro _; rfl
  b34EssenceProfile := by exact taggedExtended.property.b34EssenceProfile
  b35PowerConceptionHasObjectInProfile := by exact taggedExtended.property.b35PowerConceptionHasObjectInProfile
  b35EssentialConsequenceNecessarilyExists := by exact taggedExtended.property.b35EssentialConsequenceNecessarilyExists
  b36ModalExpressionExpressesEssence := fun _ _ _ hg aff _ _ => ⟨aff.1,hg.1.1,rfl⟩
  b36ExpressedPowerGivesLocalEffect := by
    intro _ x _ powered _
    have nz : x ≠ (0 : Nat) := powered.1
    have eff : featureBase.I36Statement := scopedI36Realized
    obtain ⟨y,dy | fy⟩ := eff x trivial
    · exact (nz dy.1).elim
    · exact ⟨y,fy⟩
  b08s2DefinitionDoesNotFixMultiplicity := by exact taggedExtended.property.b08s2DefinitionDoesNotFixMultiplicity
  b08s2ActualIndividualHasCause := fun _ _ => ⟨(0 : Nat),.inl (.inl (.inl rfl))⟩
  b08s2PluralCensusHasReason := by
    intro k x size ⟨y,z,hy,hz,ne⟩ count _
    have above : Nat.le 3 x := by
      rcases hy.2 with h | h
      · rcases hz.2 with h' | h'
        · exact (ne (h.trans h'.symm)).elim
        · exact h'.1
      · exact h.1
    exact ⟨(0 : Nat),count,rfl,above⟩
  b08s2InternalReasonWouldFixDefinition := by exact taggedExtended.property.b08s2InternalReasonWouldFixDefinition
  b08s2ExternalCensusReasonTransmitsToIndividuals := by
    intro c k x size h _ y hy
    have yt : (3 : Nat) ≤ y := by
      rcases hy.2 with e | dy
      · exact e.symm ▸ h.2.2
      · exact dy.2
    have cz : c = (0 : Nat) := h.2.1
    exact ⟨fun eq => (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) yt))
      (eq.symm.trans cz),.inl (.inl (.inl cz))⟩
  b31sUnderstandingContributesToSelfKnowledge := by exact taggedExtended.property.b31sUnderstandingContributesToSelfKnowledge
  b33sSameFacultiesFixDecree := by exact taggedExtended.property.b33sSameFacultiesFixDecree
  b33sActualFacultiesNotSeparateFromEssence := by exact taggedExtended.property.b33sActualFacultiesNotSeparateFromEssence
  b15sRealPartsAdmitSeparation := by exact taggedExtended.property.b15sRealPartsAdmitSeparation
  b15sSeparatedRealPartWouldLeaveGap := fun _ _ _ _ div _ => div.2.2.2.1.elim
  b17sConstitutiveFacilitySameBearer := by exact taggedExtended.property.b17sConstitutiveFacilitySameBearer
  b17sEssenceEffectDiffersRespectively := by
    intro c x ne edge same
    rcases same with eq | nz
    · exact ne eq
    · rcases edge with ((root | impossible) | joint) | additional
      · exact nz.1 root
      · exact impossible
      · exact joint
      · exact additional
  b17sExistenceEffectDiffersRespectively := fun _ _ ne _ same => ne same
  b11sIntrinsicPowerRespectsReality := by exact taggedExtended.property.b11sIntrinsicPowerRespectsReality
  b11sStrictPowerIrreflexive := by exact taggedExtended.property.b11sStrictPowerIrreflexive
  b11sAbsoluteNatureMaximalInIntrinsicPower := by exact taggedExtended.property.b11sAbsoluteNatureMaximalInIntrinsicPower
  b17sConstitutiveFacilityReceivesObjectiveEssence := by exact taggedExtended.property.b17sConstitutiveFacilityReceivesObjectiveEssence
  b17sObjectiveEssenceInConstitutiveFacilityIsCaused := fun _ _ _ _ _ h => .inl (.inl (.inl h.1))
  b08s2TrueSubstanceIdeaAtExistenceHasInvariableObject := by exact taggedExtended.property.b08s2TrueSubstanceIdeaAtExistenceHasInvariableObject
  b08s2SubstantialAbsenceConceivableHasCase := by exact taggedExtended.property.b08s2SubstantialAbsenceConceivableHasCase
def featureExtendedI : EthicaPartI.ExtendedModel :=
  ⟨featureConceptualEdgeCore,featureFullIBridges⟩

/-- A single interpretation carrying the entire implemented Part I
registry and Part II's initial bundle, with both actual attributes.
Later Part II layers and the rest of the book are not fields here. -/
def featureJointThroughII : EthicaClosed.ThroughII where
  I := featureExtendedI
  II := ⟨⟨featureConceptualEdgeEpisode,featureRepairedPartIICore⟩,featureRepairedPartIIInitialBridges⟩
  inherence := ⟨fun _ self => ⟨self,self⟩,fun _ _ here => ⟨here.2,here.2⟩⟩
  representation := ⟨fun x _ => ⟨Sum.inl x,rfl⟩⟩
  explanation := EthicaClosed.FormalExplanationLaws.attributeReading featureConceptualEdgeEpisode

/-- The unified instance exercises the actual global II.3 entry
point, not a duplicated proof of its field predicates. -/
theorem featureJointII03 :
    ∃ j, featureConceptualEdgeEpisode.comprehensiveIdeaOf j (0 : Nat) ∧
      featureConceptualEdgeBase.ExistsNecessarily (featureConceptualEdgeEpisode.ideaMode j) ∧
      ∀ d : Nat, featureConceptualEdgeBase.InGod d (featureConceptualEdgeEpisode.ideaMode j) ↔ d = 0 :=
  featureJointThroughII.II03 (0 : Nat) (mixedGodAt (O := Bool))

/-- Core II does not itself designate a comprehensive idea.
    Keep all other coordinates, including the actual finite ideas
    and the entire registered Part I model, unchanged. -/
def featureEpisodeWithoutComprehensiveIdea : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { featureConceptualEdgeEpisode with comprehensiveIdeaOf := fun _ _ => False }

theorem featureEpisodeWithoutComprehensiveIdeaCore :
    featureEpisodeWithoutComprehensiveIdea.CoreLaws := by
  have h := featureRepairedPartIICore
  exact ⟨h.d2,h.d3,h.d5,h.d6,h.a1,h.a2,h.a3,h.a4,h.a5⟩

theorem compositeI18AndIntellectScopeDoNotForceII03Candidate :
    featureConceptualEdgeBase.I18Statement ∧
    featureEpisodeWithoutComprehensiveIdea.CoreLaws ∧
    (∀ x, featureConceptualEdgeBase.Exists x → x ≠ (0 : Nat) →
      featureConceptualEdgeBase.inIntellectScope x) ∧
    ¬ ∃ i, featureEpisodeWithoutComprehensiveIdea.comprehensiveIdeaOf i (0 : Nat) := by
  have god := mixedGodAt (O := Bool)
  exact ⟨EthicaPartI.Extended.I18 featureExtendedI,featureEpisodeWithoutComprehensiveIdeaCore,
    fun x => featureExtendedI.property.b18ActualEffectInIntellectScope (0 : Nat) x god,
    fun ⟨_,impossible⟩ => impossible⟩

theorem compositeII03II04ActualModeInComprehensiveContent :
    ∃ r, featureConceptualEdgeEpisode.comprehensiveIdeaOf r (0 : Nat) ∧
      featureConceptualEdgeEpisode.comprehensiveContent r (3 : Nat) ∧
      featureConceptualEdgeBase.inIntellectScope (3 : Nat) := by
  have god := mixedGodAt (O := Bool)
  obtain ⟨r,root,_,_⟩ := featureJointII03
  have ne : (3 : Nat) ≠ 0 := by decide
  have scope := featureExtendedI.property.b18ActualEffectInIntellectScope (0 : Nat) (3 : Nat) god trivial ne
  exact ⟨r,root,(featureJointThroughII.II04ActualContentIffIntellectScope (0 : Nat)
    god r root (3 : Nat) ne).mpr scope,scope⟩

theorem featureJointPreservesTwoActualAttributes :
    featureConceptualEdgeEpisode.Body (4 : Nat) ∧
    featureConceptualEdgeEpisode.particularThought (106 : Nat) ∧
    featureConceptualEdgeBase.ofAttribute (4 : Nat) (1 : Nat) ∧
    featureConceptualEdgeBase.ofAttribute (106 : Nat) (2 : Nat) ∧
    (1 : Nat) ≠ 2 ∧
    featureConceptualEdgeBase.causes (108 : Nat) (.operation (4 : Nat) false) ∧
    featureConceptualEdgeBase.causes (4 : Nat) (.existence (8 : Nat)) ∧
    ¬ featureConceptualEdgeBase.causes (4 : Nat)
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6))) :=
  ⟨featureOwnBody,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,by decide,
     .inl featureParallelEdgesRemainActual.1,.inl featureParallelEdgesRemainActual.2.1,
    fun edge => (featureNoCrossAttributeDetermination 4 (Sum.inr 6) false featureOwnBody).1
      (compositeFormalExistenceOnly 4 (Sum.inr 6) edge)⟩

theorem featureJointContainment : ContainmentBridges featureConceptualEdgeEpisode := by
  constructor
  · intro g x hg
    exact ⟨fun _ => ⟨(1 : Nat),hg.1.1,rfl⟩,fun _ => .inl (.inl (.inl hg.1.1))⟩
  · intro g x root i hg whole rr ri
    have root0 : root = (Sum.inl 0 : IdeaCoordinate) := whole.1
    subst root
    have idea := essenceTag i x ri
    subst i
    exact ⟨fun _ => .inl (.inl (.inl rfl)),fun _ => ⟨⟨x,rfl⟩,rfl⟩⟩
  · intro x i _ _ tag
    exact essenceTag i x tag

theorem featureJointFiniteIdeas : FiniteIdeaBridges featureConceptualEdgeEpisode where
  b09ActualSingularIdeaHasFiniteFormalMode := by
    intro i singular
    exact featureFiniteIdeaLaws.b09ActualSingularIdeaHasFiniteFormalMode i singular
  b09PriorFiniteThoughtStateHasIdeaBearer := by
    intro w i o p singular cause op
    exact featureFiniteIdeaLaws.b09PriorFiniteThoughtStateHasIdeaBearer w i o p singular (compositeFormalExistenceOnly _ i cause) op

theorem featureJointOccurrences : ObjectOccurrenceBridges featureConceptualEdgeEpisode where
  b09cComprehensiveIdeaCoversFormallyOperatingOccurrence := by
    intro g root x op j hg full rootReal tag finite occur
    exact featureOccurrenceBridges.b09cComprehensiveIdeaCoversFormallyOperatingOccurrence
      g root x op j hg full rootReal tag finite occur
  b09cOccurrenceHasCausalTarget := by
    intro x o i occurs
    obtain ⟨y,tag,edge⟩ := featureOccurrenceBridges.b09cOccurrenceHasCausalTarget x o i occurs
    exact ⟨y,tag,.inl edge⟩
  b09cCausalEdgeAndFormalPredecessorAlign := by
    intro x o i j p tag occurrence actual connected cause
    have eq := existenceTag j x tag
    subst j
    obtain ⟨_,target,old⟩ := featureOccurrenceBridges.b09cOccurrenceHasCausalTarget x o i occurrence
    exact featureOccurrenceBridges.b09cCausalEdgeAndFormalPredecessorAlign
      x o i (.inl x) p tag occurrence actual (show featureBase.causes x (featureBase.ideatum i) from target.symm ▸ old)
      (compositeFormalExistenceOnly _ i cause)

theorem featureJointHumanOrigin : HumanEssenceBridges featureConceptualEdgeEpisode := by
  constructor
  · intro s ss _ w _
    have zero : (s : Nat) = (0 : Nat) := ss.1
    exact .inr (fun eq => (by decide : (0 : Nat) ≠ 3) (zero.symm.trans eq))
  · intro h _ actual
    exact ⟨h,actual,fun _ _ => ⟨id,id⟩⟩

theorem featureJointMindConstitution : MindConstitutionBridges featureConceptualEdgeEpisode := by
  constructor
  · intro h _ _ _ hh _ _ _ _ _ _ _
    exact ⟨(Sum.inl 4 : IdeaCoordinate),⟨rfl,hh⟩,trivial⟩
  · intro h i primary _
    exact ⟨(4 : Nat),congrArg taggedIdeatum primary.1,trivial⟩
  · intro h i x _ primary repr _ notFinite
    have x4 : (x : Nat) = (4 : Nat) := Sum.inl.inj ((existenceTag i x repr).symm.trans primary.1)
    exact (notFinite (x4.symm ▸ taggedFinite 4 (by decide))).elim
  · intro h i x primary repr stable w _
    have x4 : (x : Nat) = (4 : Nat) := Sum.inl.inj ((existenceTag i x repr).symm.trans primary.1)
    obtain ⟨k,fin⟩ := (x4.symm ▸ taggedFinite 4 (by decide) : featureConceptualEdgeBase.FiniteDeterminate x).2.2
    exact (stable.1 k fin).elim

theorem featureJointMindPart : MindPartBridges featureConceptualEdgeEpisode := by
  constructor
  · intro h i x primary _ _
    exact primary.2
  · intro _ _ _; exact Iff.rfl
  · intro h x o i j p primary _ occur _ _ _
    exact .inl ⟨.inl occur.1,primary.2⟩

theorem featureJointMindBody : MindBodyBridges featureConceptualEdgeEpisode := by
  constructor
  · intro h hh _
    refine ⟨(4 : Nat),(4 : Nat),(Sum.inl 4 : IdeaCoordinate),false,featureOwnBody,
      taggedFinite 4 (by decide),⟨hh,rfl,.inl rfl⟩,rfl,rfl,?_⟩
    intro i rep; exact .inl ⟨.inl rep.1,hh⟩
  · intro h x b o i j primary tag ne rep _
    have x4 : (x : Nat) = (4 : Nat) := Sum.inl.inj ((existenceTag j x tag).symm.trans primary.1)
    exact ne (x4.trans rep.2.symm)
  · intro h j x primary tag _
    exact ⟨primary.2,Sum.inl.inj ((existenceTag j x tag).symm.trans primary.1)⟩
  · intro h x dx
    exact ⟨(Sum.inl 4 : IdeaCoordinate),⟨rfl,dx.1⟩,
      congrArg (fun n : Nat => (EthicaTarget.existence n : EthicaTarget Nat Bool)) dx.2.symm,
      dx.2.symm ▸ taggedFinite 4 (by decide)⟩
  · intro h b x y _ _ db dx ne _
    exact (ne (dx.2.trans db.2.symm)).elim
  · intro h b i aff hh sensed _ primary _
    exact ⟨hh,sensed.2.1,primary.1⟩

structure FeatureThroughII13 where
  model : EthicaClosed.ThroughIIConstitution
  containment : ContainmentBridges model.N

def featureJointThroughII13 : FeatureThroughII13 where
  model := {
    toThroughII := featureJointThroughII
    humanOrigin := featureJointHumanOrigin
    constitution := featureJointMindConstitution
    partInIntellect := featureJointMindPart
    finiteIdeas := featureJointFiniteIdeas
    occurrences := featureJointOccurrences
    bodilyComposition := featureJointMindBody }
  containment := featureJointContainment

/-- Call the actual proof chain; extract the same observation by
the fixed constitutive body, mind and occurrence tags. -/
theorem featureJointII13ActualDistinctIdea :
    featureConceptualEdgeEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
      featureConceptualEdgeEpisode.primaryIdeaFor (Sum.inl 4) (3 : Nat) ∧
      featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) false ∧
      featureConceptualEdgeEpisode.divineIdeaQuaMind (Sum.inl 8) (3 : Nat) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
      (Sum.inl 4 : IdeaCoordinate) ≠ Sum.inl 8 := by
  obtain ⟨b,j,body,finite,primary,tag,db,_,each⟩ :=
    featureJointThroughII13.model.II13 (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have b4 : b = (4 : Nat) := db.2
  subst b
  have j4 : j = (Sum.inl 4 : IdeaCoordinate) := primary.1
  subst j
  obtain ⟨i,represented,actual,qua,perceived⟩ := each false rfl
  have i8 : i = (Sum.inl 8 : IdeaCoordinate) := represented.1
  subst i
  exact ⟨db,primary,represented,qua,perceived,by intro eq; cases eq⟩

/-- For the very body selected by II.13, keep global necessity,
    finite determination, and local absence apart. -/
theorem compositeII11II13BodyNecessityDoesNotSetHumanIntrinsicExistence :
    featureConceptualEdgeEpisode.primaryIdeaFor (Sum.inl 4) (3 : Nat) ∧
    featureConceptualEdgeEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    featureConceptualEdgeBase.ExistsNecessarily (4 : Nat) ∧
    featureConceptualEdgeBase.hasDeterminateExistence (4 : Nat) ∧
    ¬ featureConceptualEdgeBase.StableInfiniteEffect (4 : Nat) ∧
    ¬ (∀ w, featureConceptualEdgeEpisode.intrinsicCaseAdmissible w →
      featureConceptualEdgeEpisode.intrinsicExists w (3 : Nat)) := by
  let F := featureJointThroughII13.model
  obtain ⟨b,j,_,finite,primary,tag,direct,necessary,notStable,w,admissible,absent⟩ :=
    F.II13PrimaryBodyNecessaryYetNotStable (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have b4 : b = (4 : Nat) := direct.2
  have j4 : j = (Sum.inl 4 : IdeaCoordinate) := primary.1
  subst b; subst j
  obtain ⟨k,kind⟩ := finite.2.2
  exact ⟨primary,direct,necessary,F.II11DeterminationIfFiniteKind (3 : Nat) (4 : Nat)
    (Sum.inl 4) rfl primary tag finite.1 k kind,notStable,fun all => absent (all w admissible)⟩

/-- II.8c on this same root. The one body-essence idea is formally
included and supports a further temporal reading on the concrete
interval; the two roles do not equate the object's two tags. -/
theorem featureJointII08ActualBody :
    featureConceptualEdgeEpisode.objectiveIncludedIn (Sum.inr 4) (Sum.inl 0) ∧
      featureConceptualEdgeEpisode.ideaRepresentsTemporalExistence (Sum.inr 4) (4 : Nat) ∧
      (Sum.inr 4 : IdeaCoordinate) ≠ Sum.inl 4 := by
  have dur : featureConceptualEdgeEpisode.Duration (4 : Nat) (false : Bool) (false : Bool) :=
    ⟨⟨.inl rfl,fun t _ ht => .inl (.inr (ht.elim id (fun impossible => Bool.noConfusion impossible)))⟩,fun no => no⟩
  have h := EthicaPartII.Extended.II08cConditional featureExtendedI featureJointThroughII.II
    featureJointContainment (0 : Nat) (4 : Nat) (Sum.inl 0) (Sum.inr 4)
    (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩ rfl rfl ⟨(1 : Nat),rfl,rfl⟩
  exact ⟨h.1,h.2 trivial ⟨false,false,dur⟩,by intro eq; cases eq⟩

def compositeMotion : BodyMotion featureConceptualEdgeEpisode where
  motionAt := featureMotion.motionAt
  admissibleTime := featureMotion.admissibleTime
  simpleBody := featureMotion.simpleBody
  isMotionRestOperation := featureMotion.isMotionRestOperation
  operationAgreesWithState := featureMotion.operationAgreesWithState
  jointlyDeterminesEffect (b e : Nat) (o : Bool) := b = 4 ∧
    ((e = 108 ∧ o = false) ∨ (e = 120 ∧ o = true))
  participatesInEffectNature (x : Nat) (o : Bool) :=
    x = 4 ∨ (x = 108 ∧ o = false) ∨ (x = 120 ∧ o = true)
  impactAgainstImmovableBody (p q : Nat) (o : Bool) := p = 108 ∧ q = 112 ∧ o = true
  equalityOfIncidentAndReflectedAngle := featureMotion.equalityOfIncidentAndReflectedAngle
  reflectionContinuesMotion := featureMotion.reflectionContinuesMotion

def compositeParts : HumanBodyVocabulary compositeMotion where
  minDiversity := 2
  bodyPartOf (p b : Nat) := b = 4 ∧ (p = 108 ∨ p = 112 ∨ p = 116)
  intricatelyComposite (p : Nat) := p = 108 ∨ p = 112 ∨ p = 116
  partKind p := p
  fluidPart (p : Nat) := p = 108
  softPart (p : Nat) := p = 112
  hardPart (p : Nat) := p = 116
  externallyAffects e z op := featureConceptualEdgeBase.causes e (.operation z op)
  disposesExternal b e op := featureConceptualEdgeBase.causes b (.operation e op)
  movesExternal b e op := featureConceptualEdgeBase.causes b (.operation e op)
  continuouslyDependsForRenewal (b e : Nat) := b = 4 ∧ (e = 108 ∨ e = 112)
  repeatedlyDrivesPartInto (e p q : Nat) := e = 120 ∧ p = 108 ∧ q = 112
  surfaceChangesOnRepeatedImpact (e p q : Nat) := e = 120 ∧ p = 108 ∧ q = 112
  impressesTraceOf (q p e : Nat) := e = 120 ∧ p = 108 ∧ q = 112

private theorem compositeBodyAt (x : Nat) (nz : x ≠ 0) (own : occurrenceAttribute x = 1) :
    featureConceptualEdgeEpisode.Body x :=
  ⟨featureExplicitNonDivineMode x nz,(0 : Nat),(1 : Nat),mixedGodAt (O := Bool),rfl,rfl,
    ⟨nz,own.symm⟩,⟨nz,own.symm⟩⟩

private def compositeTwoOps (i : Fin 2) : Bool := decide (i.val = (1 : Nat))
private theorem compositeTwoOpsInj (i j : Fin 2) (eq : compositeTwoOps i = compositeTwoOps j) : i = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  unfold compositeTwoOps at eq
  by_cases a : i.val = (1 : Nat) <;> by_cases b : j.val = (1 : Nat) <;> simp_all <;> omega

private def compositeTwoParts (i : Fin 2) : Nat := 108 + 4*i.val
private theorem compositeTwoPartsInj (i j : Fin 2) (eq : compositeTwoParts i = compositeTwoParts j) : i = j := by
  apply Fin.ext
  unfold compositeTwoParts at eq
  omega

private theorem compositeTwoPartOptions (i : Fin 2) : compositeTwoParts i = 108 ∨ compositeTwoParts i = 112 := by
  have lt := i.isLt
  unfold compositeTwoParts
  by_cases z : i.val = 0 <;> omega

private theorem compositeReceptive (z : Nat)
    (location : z = 4 ∨ compositeParts.bodyPartOf z (4 : Nat)) (op : Bool) :
    ∃ e : Nat, featureConceptualEdgeEpisode.Body e ∧ e ≠ 4 ∧
      compositeParts.externallyAffects e z op := by
  have aux (x : Nat) (next : occurrenceNext x ≠ 0) (outside : occurrenceNext x ≠ 4)
      (attr : occurrenceAttribute (occurrenceNext x) = 1) (low : 3 ≤ x) :
      ∃ e : Nat, featureConceptualEdgeEpisode.Body e ∧ e ≠ 4 ∧
        compositeParts.externallyAffects e x op :=
    ⟨occurrenceNext x,compositeBodyAt _ next attr,outside,.inl (.inl (.inr ⟨low,rfl⟩))⟩
  rcases location with h | ⟨_,h | h | h⟩ <;> subst z
  all_goals exact aux _ (by decide) (by decide) rfl (by decide)

theorem compositeBodyPostulates : SixBodyPostulates compositeParts := by
  constructor
  · decide
  · intro h b human direct body
    have hb : b = (4 : Nat) := direct.2
    subst b
    refine ⟨⟨compositeTwoParts,fun i => ?_,compositeTwoPartsInj⟩,
      (108 : Nat),(112 : Nat),⟨rfl,.inl rfl⟩,⟨rfl,.inr (.inl rfl)⟩,by
        change (108 : Nat) ≠ 112; decide⟩
    have alt : compositeTwoParts i = 108 ∨ compositeTwoParts i = 112 ∨ compositeTwoParts i = 116 := (compositeTwoPartOptions i).elim Or.inl (fun right => Or.inr (Or.inl right))
    exact ⟨⟨rfl,alt⟩,alt⟩
  · intro h b human direct body
    have hb : b = (4 : Nat) := direct.2
    subst b
    exact ⟨⟨(108 : Nat),⟨rfl,.inl rfl⟩,rfl⟩,
      ⟨(112 : Nat),⟨rfl,.inr (.inl rfl)⟩,rfl⟩,
      (116 : Nat),⟨rfl,.inr (.inr rfl)⟩,rfl⟩
  · intro h b human direct body z wherePart
    have hb : b = (4 : Nat) := direct.2
    subst b
    exact ⟨compositeTwoOps,fun i => compositeReceptive z wherePart (compositeTwoOps i),compositeTwoOpsInj⟩
  · intro h b human direct body
    have hb : b = (4 : Nat) := direct.2
    subst b
    refine ⟨compositeTwoParts,fun i => ?_,compositeTwoPartsInj⟩
    have alt := compositeTwoPartOptions i
    rcases alt with l | r
    · rw [l]; exact ⟨compositeBodyAt 108 (by decide) rfl,by change (108 : Nat) ≠ 4; decide,⟨rfl,.inl rfl⟩⟩
    · rw [r]; exact ⟨compositeBodyAt 112 (by decide) rfl,by change (112 : Nat) ≠ 4; decide,⟨rfl,.inr rfl⟩⟩
  · intro h b p q e _ _ _ _ _ _ _ _ _ repeatImpact
    exact ⟨repeatImpact,repeatImpact⟩
  · intro h b human direct body
    have hb : b = (4 : Nat) := direct.2
    subst b
    have motion (i : Fin 2) : ∃ e : Nat, featureConceptualEdgeEpisode.Body e ∧ e ≠ (4 : Nat) ∧
        featureConceptualEdgeBase.causes (4 : Nat) (.operation e (compositeTwoOps i)) :=
      ⟨8,compositeBodyAt 8 (by decide) rfl,by decide,.inl (.inl (.inr ⟨by decide,rfl⟩))⟩
    exact ⟨⟨compositeTwoOps,motion,compositeTwoOpsInj⟩,⟨compositeTwoOps,motion,compositeTwoOpsInj⟩⟩

def compositeIdeaParts : IdeaCompositionBridges compositeParts where
  ideaProperPartOf i j :=
    ∃ p b, compositeParts.bodyPartOf p b ∧
      i = (Sum.inl p : IdeaCoordinate) ∧ j = (Sum.inl b : IdeaCoordinate) ∧
      featureConceptualEdgeEpisode.ideaConnection i j ∧
      ∃ e root, featureConceptualEdgeBase.ideatum e = .essence p ∧
        featureConceptualEdgeEpisode.objectiveIncludedIn e root ∧
        featureConceptualEdgeEpisode.ideaRepresentsTemporalExistence e p
  b15RootRepresentsGodExistence := by
    intro g root _ full
    have root0 : root = (Sum.inl 0 : IdeaCoordinate) := full.1
    subst root
    exact congrArg EthicaTarget.existence full.2.symm
  b15PartsHaveDurationalAndEssentialWitnesses := by
    intro g b p hg body part
    have hb : b = (4 : Nat) := part.1
    subst b
    have different : (p : Nat) ≠ (4 : Nat) := by
      intro eq
      rcases part.2 with h | h | h <;>
        have falseEq : (4 : Nat) = _ := eq.symm.trans h <;> omega
    have dur : featureConceptualEdgeEpisode.Duration p (false : Bool) (false : Bool) :=
      ⟨⟨.inl rfl,fun t _ ht => .inl (.inr (ht.elim id (fun impossible => Bool.noConfusion impossible)))⟩,id⟩
    exact ⟨different,trivial,⟨false,false,dur⟩,⟨(1 : Nat),hg.1.1,rfl⟩,
      Sum.inr p,Sum.inl p,rfl,rfl⟩
  b15PartExertsConstitutiveCause := by
    intro b p _ part _
    have hb : b = (4 : Nat) := part.1
    subst b
    rcases part.2 with h | h | h
    · rw [h]; exact .inl (.inl (.inr ⟨by decide,rfl⟩))
    · exact .inr ⟨rfl,.inl h⟩
    · exact .inr ⟨rfl,.inr h⟩
  b15ContainmentAndConstitutiveOrderAreMereological := by
    intro b p root e i j part _ re ri rj included temporal ordered
    exact ⟨p,b,part,existenceTag i p ri,existenceTag j b rj,ordered,e,root,re,included,temporal⟩

theorem compositeActualBodyIdeaII15 :
    AtLeast (IdeaCoordinate) 2 (fun i => compositeIdeaParts.ideaProperPartOf i (Sum.inl 4)) := by
  obtain ⟨b,j,_,_,hp,_,parts,ideas,each,injParts,injIdeas⟩ :=
    featureJointThroughII13.model.II15 featureJointContainment compositeMotion compositeParts compositeBodyPostulates
      compositeIdeaParts (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have j4 : j = (Sum.inl 4 : IdeaCoordinate) := hp.1
  subst j
  exact ⟨ideas,fun a => (each a).2.2,injIdeas⟩

theorem compositePerception : PerceptionBridges compositeParts :=
  ⟨fun _ _ _ _ direct _ => direct.2,fun _ _ _ _ direct _ => direct.2⟩

theorem compositeActualDualOperationCoverageII14 :
    AtLeast Bool 2 (fun o => AffectedInput compositeParts (4 : Nat) o ∧
       PerceivesBodilyOperation (N := featureConceptualEdgeEpisode) (3 : Nat) (4 : Nat) o) ∧
    AtLeast Bool 2 (fun o => AffectingOutput compositeParts (4 : Nat) o ∧
       PerceivesBodilyOperation (N := featureConceptualEdgeEpisode) (3 : Nat) (4 : Nat) o) := by
  obtain ⟨b,_,own,_,input,output⟩ := EthicaPartII.Extended.II14 featureExtendedI featureJointThroughII.II
    featureJointHumanOrigin featureJointMindConstitution featureJointMindPart featureJointFiniteIdeas
    featureJointOccurrences featureJointMindBody compositeMotion compositeParts compositeBodyPostulates
      compositePerception (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have eq : b = (4 : Nat) := own.2
  subst b
  exact ⟨input,output⟩

theorem compositeII14DoesNotIndividuateTwoPercepts :
    ¬ IndividualPerceptsSeparateOperations (N := featureConceptualEdgeEpisode) (3 : Nat) (4 : Nat) :=
  fun separable => Bool.noConfusion (separable (Sum.inl 8) false true
    featureJointII13ActualDistinctIdea.2.2.2.2.1 ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

abbrev compositeC := featureJointThroughII13.model

theorem compositeInteraction : InteractionLaws compositeMotion :=
  ⟨fun _ _ _ j => ⟨.inl j.1,.inr j.2⟩,fun _ _ _ hit => ⟨hit.2.2,hit.2.2⟩⟩

def compositeAffection : AffectionContent compositeMotion where
  ideaInvolvesBodyNature i c :=
    ∃ b o, featureConceptualEdgeEpisode.occurrenceRepresentedBy i b o ∧
      featureConceptualEdgeBase.dependsForKnowledge (.operation b o) c ∧
      featureConceptualEdgeBase.includesInKnowledge (.operation b o) c
  b16ParticipantIsKnowledgeRelevantCause := by
    intro x y c o joint which participates
    obtain ⟨hx,alt⟩ := joint
    subst x
    rcases alt with ⟨hy,ho⟩ | ⟨hy,ho⟩
    · subst y; subst o
      rcases which with eq | eq
      · subst c; exact .inl (.inr ⟨rfl,rfl,rfl⟩)
      · subst c; exact .inl (.inl (.inr ⟨by decide,rfl⟩))
    · subst y; subst o
      rcases which with eq | eq
      · subst c; exact .inr ⟨rfl,rfl,.inl rfl⟩
      · subst c; exact .inr ⟨rfl,rfl,.inr rfl⟩
  b16KnowledgeDependenceYieldsContent _ _ _ _ repr know inc := ⟨_,_,repr,know,inc⟩
  b16AffectionMakesBodilyOccurrence _ _ _ _ _ joint := joint.1

/-- A replay is read from the retained 120 trace, with an independent
association from the learned pair. The two presentational outputs
need not be current perceptions of an external body's presence. -/
def compositeImagination : ImaginationVocabulary compositeParts where
  affectAt b e o (t : Bool) := compositeMotion.jointlyDeterminesEffect b e o ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase t b ∧
    (t = false ∨ compositeParts.impressesTraceOf (112 : Nat) (108 : Nat) e ∨ (e = (108 : Nat) ∧ t = true ∧ compositeParts.impressesTraceOf (112 : Nat) (108 : Nat) (120 : Nat)))
  blocksPresence _ _ _ := False
  presentsAsHere h e i t :=
    ∃ b o, featureConceptualEdgeEpisode.directMindObject h b ∧
      compositeMotion.jointlyDeterminesEffect b e o ∧
      featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase t b ∧
      featureConceptualEdgeEpisode.occurrenceRepresentedBy i b o ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
      compositeAffection.ideaInvolvesBodyNature i e
  returnedFromTrace (b e : Nat) (t : Bool) :=
    b = 4 ∧ e = 120 ∧ t = true ∧ compositeParts.impressesTraceOf (112 : Nat) (108 : Nat) e
  remembersAt h (d : Nat) (t : Bool) :=
    d = 108 ∧ t = true ∧
      ∃ i, featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
        compositeAffection.ideaInvolvesBodyNature i d

theorem compositeReplayBridges : ImaginationBridges compositeParts compositeImagination compositeAffection :=
  ⟨fun _ _ _ _ actual => actual.1,
    fun _ b _ o _ _ direct affected _ perceived rep outer =>
      ⟨b,o,direct,affected.1,affected.2.1,rep,perceived,outer⟩,
    fun _ _ _ _ _ _ _ _ _ returned _ _ _ _ =>
      ⟨true,⟨returned.1,.inr ⟨returned.2.1,rfl⟩⟩,.inr (.inl returned.1),
        .inr (.inl returned.2.2.2)⟩⟩

def compositeOwnBodyKnowledge : BodyKnowledge compositeParts compositeAffection compositeImagination where
  knowsPresentOwnBody h b :=
    ∃ i, featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
      compositeAffection.ideaInvolvesBodyNature i b
  directBodyKnowledge h b :=
    ∃ j, featureConceptualEdgeEpisode.primaryIdeaFor j h ∧
      featureConceptualEdgeBase.ideatum j = .existence b ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea h j
  bodilyAffectionEvidence h b i := featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
    compositeAffection.ideaInvolvesBodyNature i b
  b19RenewingBodyProvidesLinkedRepresentation := by
    intro b p body renewal
    have eq : b = (4 : Nat) := renewal.1
    subst b
    refine ⟨?_,Sum.inl p,rfl⟩
    rcases renewal.2 with eq | eq
    · rw [eq]; exact .inl (.inl (.inr ⟨by decide,rfl⟩))
    · exact .inr ⟨rfl,.inl eq⟩
  b19RenewalScopeNotMindAlone := by
    intro h b j p i primary _ _ _ _ qua
    have eq : j = (Sum.inl 4 : IdeaCoordinate) := primary.1
    subst j
    rcases qua with prior | reflect
    · rcases prior.1 with z | z | z | z | z <;> cases z
    · rcases reflect.1 with z | z <;> cases z
  b19DirectKnowledgeRequiresConstitutivePercept := by
    intro h b j primary _ known
    obtain ⟨k,other,_,seen⟩ := known
    have eq : j = k := primary.1.trans other.1.symm
    exact eq.symm ▸ seen
  b19ChannelsExhaustOwnBodyKnowledge _ _ _ _ known := .inr known
  b19PerceivedAffectionRevealsPresentOwnBody _ _ _ _ i _ _ _ _ seen inner :=
    ⟨⟨seen,inner⟩,i,seen,inner⟩

def compositeAffectionLayer : EthicaClosed.ThroughIIConstitution.AffectionLayer compositeC where
  motion := compositeMotion
  humanBody := compositeParts
  interaction := compositeInteraction
  content := compositeAffection
  imagination := compositeImagination
  replay := compositeReplayBridges
  postulates := compositeBodyPostulates
  ownBodyKnowledge := compositeOwnBodyKnowledge

theorem compositeActualAffectionBothBodies :
    compositeAffection.ideaInvolvesBodyNature (Sum.inl 8) (4 : Nat) ∧
    compositeAffection.ideaInvolvesBodyNature (Sum.inl 8) (108 : Nat) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) := by
  obtain ⟨i,rep,live,qua,seen,own,outer⟩ := compositeC.II16Perceived compositeAffectionLayer
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) rfl trivial (mixedGodAt (O := Bool))
    ⟨rfl,rfl⟩ (compositeBodyAt 108 (by decide) rfl) false ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  have eq : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  subst i
  exact ⟨own,outer,seen⟩

theorem compositeActualPresenceMediated :
    ImaginesAt compositeParts compositeImagination (3 : Nat) (108 : Nat) (false : Bool) ∧
      ¬ compositeOwnBodyKnowledge.directBodyKnowledge (3 : Nat) (4 : Nat) ∧
      compositeOwnBodyKnowledge.knowsPresentOwnBody (3 : Nat) (4 : Nat) := by
  obtain ⟨i,rep,live,seen,presents⟩ := compositeC.II17 compositeAffectionLayer
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) rfl trivial (mixedGodAt (O := Bool))
    ⟨rfl,rfl⟩ (compositeBodyAt 108 (by decide) rfl) false false
    ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩ (fun blocked => blocked)
  obtain ⟨b,_,_,direct,_,_,_,notDirect,_⟩ := compositeC.II19 compositeAffectionLayer
    (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have eq : b = (4 : Nat) := direct.2
  subst b
  exact ⟨⟨i,seen,presents⟩,notDirect,
    Sum.inl 8,compositeActualAffectionBothBodies.2.2,compositeActualAffectionBothBodies.1⟩

def compositeReflectionLinks : ReflectiveBridges featureConceptualEdgeEpisode where
  unionOfIdeaAndThing j x :=
    featureConceptualEdgeBase.ideatum j = .existence x ∧
      featureConceptualEdgeBase.Exists (featureConceptualEdgeEpisode.ideaMode j)
  b20ComprehensiveThoughtSuppliesReflectiveCandidate _ _ _ _ j _ _ _ _ _ _ _ :=
    ⟨Sum.inl (featureConceptualEdgeEpisode.ideaMode j),false,rfl,trivial,trivial⟩
  b21ActualObjectAndPerceptionSupportFirstUnion _ _ _ _ _ tag _ _ := ⟨tag,trivial⟩
  b21PreservesSameUnionUnderOneLevelOfReflection _ _ _ _ _ tag actual := ⟨tag,actual⟩

def compositeReflection : EthicaClosed.ThroughIIConstitution.ReflectionLayer compositeC :=
  ⟨compositeReflectionLinks⟩

theorem compositeActualII21DistinctReflection :
    compositeReflectionLinks.unionOfIdeaAndThing (Sum.inl 4) (4 : Nat) ∧
      compositeReflectionLinks.unionOfIdeaAndThing (Sum.inl 223) (223 : Nat) ∧
      (Sum.inl 4 : IdeaCoordinate) ≠ Sum.inl 223 := by
  obtain ⟨b,j,k,direct,primary,tag,first,refTag,live,inhere,second⟩ :=
    compositeC.II21 compositeReflection (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have bodyEq : b = (4 : Nat) := direct.2
  have ideaEq : j = (Sum.inl 4 : IdeaCoordinate) := primary.1
  subst b; subst j
  have refEq : k = (Sum.inl 223 : IdeaCoordinate) := existenceTag k 223 refTag
  subst k
  exact ⟨first,second,by intro eq; have impossible := Sum.inl.inj eq; omega⟩

/-- Make just the actual occurrence's one-level reflection
available to its original finite subject. Its primary constituent
remains outside perception, against a direct-body reading. -/
theorem compositeMeta : MetaperceptionBridges featureConceptualEdgeEpisode compositeReflectionLinks :=
  ⟨fun _ _ _ i _ _ _ => ⟨Sum.inl (featureConceptualEdgeEpisode.ideaMode i),rfl,trivial⟩,by
    intro h b o j r i k own primary union rr ref occurrence source rk actual
    have eq : i = (Sum.inl 8 : IdeaCoordinate) := occurrence.1
    subst i
    have k219 := existenceTag k 219 rk
    exact .inr ⟨.inl k219,own.1⟩⟩

theorem compositeActualII22ProperReflection :
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 219) ∧
    ¬ featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 4) ∧
    (Sum.inl 8 : IdeaCoordinate) ≠ Sum.inl 219 := by
  obtain ⟨b,own,each⟩ := compositeC.II22 compositeReflection compositeMeta (3 : Nat) (0 : Nat)
    rfl trivial (mixedGodAt (O := Bool))
  have b4 : b = (4 : Nat) := own.2
  subst b
  obtain ⟨i,k,rep,fi,see,rk,fk,contained,qua,seeK,rest⟩ := each false rfl
  have i8 : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  subst i
  have k219 := existenceTag k 219 rk
  subst k
  refine ⟨see,seeK,?_,by intro eq; cases eq⟩
  rintro (old | reflected)
  · rcases old.1 with z | z | z | z | z <;> cases z
  · rcases reflected.1 with z | z <;> cases z

def compositeSelfKnowledge : SelfKnowledge featureConceptualEdgeEpisode compositeParts
    compositeAffection compositeImagination compositeOwnBodyKnowledge where
  knowsSelf h :=
    ∃ b o i k, featureConceptualEdgeEpisode.directMindObject h b ∧
      featureConceptualEdgeEpisode.occurrenceRepresentedBy i b o ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
      compositeAffection.ideaInvolvesBodyNature i b ∧
      featureConceptualEdgeBase.ideatum k = .existence (featureConceptualEdgeEpisode.ideaMode i) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea h k
  directSelfKnowledge h := ∃ b, featureConceptualEdgeEpisode.directMindObject h b ∧
    compositeOwnBodyKnowledge.directBodyKnowledge h b
  b23AlignedDirectScope _ _ own given := by
    obtain ⟨b,other,direct⟩ := given
    exact (other.2.trans own.2.symm) ▸ direct
  b23SelfKnowledgeIsDirectOrThroughBodilyAffection _ b own knows := by
    obtain ⟨x,o,i,k,dx,rep,see,_,_,_⟩ := knows
    have eq : x = b := dx.2.trans own.2.symm
    have actual : featureConceptualEdgeEpisode.objectOccurrence b o := own.2
    exact .inr ⟨o,i,actual,eq ▸ rep,see⟩
  b23ReflectionOnBodilyAffectionCountsAsSelfKnowledge _ b o i k own rep perceive involvement tag reflected :=
    ⟨b,o,i,k,own,rep,perceive,involvement,tag,reflected⟩

theorem compositeActualII23MediatedSelf :
    compositeSelfKnowledge.knowsSelf (3 : Nat) ∧ ¬ compositeSelfKnowledge.directSelfKnowledge (3 : Nat) := by
  obtain ⟨b,own,notDirect,_,via⟩ := compositeC.II23 compositeAffectionLayer compositeReflection compositeMeta
    compositeSelfKnowledge (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have b4 : b = (4 : Nat) := own.2
  subst b
  exact ⟨via (108 : Nat) false ⟨rfl,.inl ⟨rfl,rfl⟩⟩ rfl,notDirect⟩

theorem compositeAssociation : AssociationBridges compositeParts compositeImagination where
  b18ReplayOfOneCuesOtherDisposition := by
    intro b e d t learned ne cue
    obtain ⟨earlier,o,p,_,other⟩ := learned
    have distinct : d ≠ (120 : Nat) := fun eq => ne (cue.2.1.trans eq.symm)
    have is108 : d = (108 : Nat) := other.1.2.elim And.left (fun alt => (distinct alt.1).elim)
    exact ⟨false,⟨cue.1,.inl ⟨is108,rfl⟩⟩,.inr (.inl cue.1),
      .inr (.inr ⟨is108,cue.2.2.1,cue.2.1 ▸ cue.2.2.2⟩)⟩
  b18AssociatedPresentationIsRecall := by
    intro h b e d t _ learned ne cue imagines
    obtain ⟨earlier,o,p,_,other⟩ := learned
    have distinct : d ≠ (120 : Nat) := fun eq => ne (cue.2.1.trans eq.symm)
    have is108 : d = (108 : Nat) := other.1.2.elim And.left (fun alt => (distinct alt.1).elim)
    obtain ⟨i,seen,_,_,_,_,_,_,_,inner⟩ := imagines
    exact ⟨is108,cue.2.2.1,i,seen,inner⟩

theorem compositeActualDelayedTraceAndAssociation :
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (4 : Nat) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (120 : Nat) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (108 : Nat) ∧
    ImaginesAt compositeParts compositeImagination (3 : Nat) (120 : Nat) true ∧
    compositeImagination.remembersAt (3 : Nat) (108 : Nat) true := by
  have not120 : ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (120 : Nat) := by
    change ¬ ((120 < 3 ∨ true = false) ∨ 120 = 4 ∨ 120 = 8)
    decide
  have not108 : ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (108 : Nat) := by
    change ¬ ((108 < 3 ∨ true = false) ∨ 108 = 4 ∨ 108 = 8)
    decide
  have cue : compositeImagination.returnedFromTrace (4 : Nat) (120 : Nat) true :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have learns : LearnedTogether compositeParts compositeImagination (4 : Nat) (120 : Nat) (108 : Nat) :=
    ⟨false,true,false,⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩,
      ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩⟩
  have traced := compositeC.II17cTrace compositeAffectionLayer (3 : Nat) (0 : Nat)
    (4 : Nat) (120 : Nat) (108 : Nat) (112 : Nat) rfl trivial (mixedGodAt (O := Bool))
    ⟨rfl,rfl⟩ (compositeBodyAt 120 (by decide) rfl) (by change (120 : Nat) ≠ 4; decide)
    ⟨rfl,.inl rfl⟩ ⟨rfl,.inr (.inl rfl)⟩ rfl rfl ⟨rfl,rfl,rfl⟩ true true
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ true cue (fun blocked => blocked) not120
  have associated := compositeC.II18 compositeAffectionLayer compositeAssociation (3 : Nat) (0 : Nat)
    (4 : Nat) (120 : Nat) rfl trivial (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩ true cue
    (108 : Nat) (compositeBodyAt 108 (by decide) rfl) (by change (108 : Nat) ≠ 120; decide)
    learns (fun blocked => blocked)
  exact ⟨.inr (.inl rfl),traced.1,not108,traced.2,associated⟩

theorem compositeTwoDistinctExternalContributorsSamePercept :
    compositeAffection.ideaInvolvesBodyNature (Sum.inl 8) (108 : Nat) ∧
    compositeAffection.ideaInvolvesBodyNature (Sum.inl 8) (120 : Nat) ∧
    (108 : Nat) ≠ 120 := by
  obtain ⟨i,rep,_,_,_,_,outer⟩ := compositeC.II16Perceived compositeAffectionLayer
    (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) rfl trivial (mixedGodAt (O := Bool))
    ⟨rfl,rfl⟩ (compositeBodyAt 120 (by decide) rfl) true ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  have i8 : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  subst i
  exact ⟨compositeActualAffectionBothBodies.2.1,outer,by decide⟩

/-- Receptivity of a bodily part does not give a duplicate
whole-body joint episode at that part. A guard on the primary
body is necessary for this pilot's use of the II.16 corollary. -/
theorem compositeUnrestrictedII16cDiversityExceedsActualScope :
    ¬ EthicaClosed.ThroughIIConstitution.ExternalDiversity compositeC compositeAffectionLayer := by
  intro rules
  have input (a : Fin 2) : ∃ e : Nat, featureConceptualEdgeEpisode.Body e ∧ e ≠ 108 ∧
      compositeParts.externallyAffects e (108 : Nat) (compositeTwoOps a) :=
    ⟨112,compositeBodyAt 112 (by decide) rfl,by decide,.inl (.inl (.inr ⟨by decide,rfl⟩))⟩
  obtain ⟨ext,acts,hit,_⟩ := rules.distinctContributors (108 : Nat)
    ⟨compositeTwoOps,input,compositeTwoOpsInj⟩
  let a : Fin 2 := ⟨0,by decide⟩
  have wrong : (108 : Nat) = 4 := (hit a).2.2.1
  exact (by decide : (108 : Nat) ≠ 4) wrong

/-- This is a predecessor in the production of an idea's formal mode.
It is not an assertion about the sole physical cause of its ideatum. -/
def compositeHistoryPrev (x : Nat) : Nat := if x = 0 then 1 else if x = 4 then 6 else x+1

def compositeHistoryInputs (x : Nat) : Prop := x = 0 ∨ x = 4 ∨ x = 108 ∨
  x = 112 ∨ x = 116 ∨ x = 120

theorem compositeHistoryPrevMode (x : Nat) (hx : compositeHistoryInputs x) :
    occurrenceMode (Sum.inl (compositeHistoryPrev x)) = occurrenceNext (occurrenceMode (Sum.inl x)) := by
  rcases hx with e | e | e | e | e | e <;> subst x <;> rfl

theorem compositeHistoryPredecessorTag (x : Nat) (i : IdeaCoordinate)
    (hx : compositeHistoryInputs x)
    (cause : featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode i)
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl x)))) :
    featureConceptualEdgeBase.ideatum i = .existence (compositeHistoryPrev x) := by
  have old := compositeFormalExistenceOnly _ (Sum.inl x) cause
  rcases (featureExistenceCauseIff _ _).mp old with root | finite
  · exact ((occurrenceIdeaHasThoughtAttribute i).1 root).elim
  · have eq : i = (Sum.inl (compositeHistoryPrev x) : IdeaCoordinate) :=
      occurrenceModeInjective (finite.2.trans (compositeHistoryPrevMode x hx).symm)
    exact congrArg taggedIdeatum eq

def compositeHistory : ExplanationScope featureConceptualEdgeEpisode where
  requiredToExplain (x c : Nat) := (compositeHistoryInputs x ∧ c = compositeHistoryPrev x) ∨ (x = 223 ∧ c = 6)
  availableInIdea i c := compositeAffection.ideaInvolvesBodyNature i c ∨
    (i = (Sum.inl 4 : IdeaCoordinate) ∧ c = (4 : Nat))

theorem compositeInteractionContentCoordinates (i : IdeaCoordinate) (e : Nat)
    (content : compositeAffection.ideaInvolvesBodyNature i e) :
    i = Sum.inl 8 ∧ (e = 0 ∨ e = 4 ∨ e = 108 ∨ e = 120) := by
  obtain ⟨b,o,repr,depends,inc⟩ := content
  have b4 : b = (4 : Nat) := repr.2
  subst b
  refine ⟨repr.1,?_⟩
  rcases depends with ((root | prior) | shared) | newer
  · exact .inl root
  · exact .inr (.inr (.inl prior.2))
  · exact .inr (.inl shared.1)
  · exact newer.2.2.elim (fun eq => .inr (.inl eq)) (fun eq => .inr (.inr (.inr eq)))

theorem compositeExternalHistory : ExternalScopeBridges compositeAffection compositeHistory where
  b25ExternalBodyHasIndependentlyCausedIdea := by
    intro b e o i joint _
    have low : (3 : Nat) ≤ e := by
      rcases joint.2 with arm | arm
      · exact arm.1.symm ▸ (by decide : (3 : Nat) ≤ 108)
      · exact arm.1.symm ▸ (by decide : (3 : Nat) ≤ 120)
    exact ⟨Sum.inl e,false,rfl,taggedFinite e low,trivial⟩
  b25ExternalHistoryNotAvailableFromInteraction := by
    intro e i j q content repr cause
    have coordinates := compositeInteractionContentCoordinates i e content
    have jEq := existenceTag j e repr
    subst j
    have hx : compositeHistoryInputs e := by
      rcases coordinates.2 with a | a | a | a
      · exact .inl a
      · exact .inr (.inl a)
      · exact .inr (.inr (.inl a))
      · exact .inr (.inr (.inr (.inr (.inr a))))
    have actualTag := compositeHistoryPredecessorTag e q.val.1 hx cause
    refine ⟨compositeHistoryPrev e,.inl ⟨hx,rfl⟩,?_⟩
    intro used
    rcases used with later | byWhole
    · have other := (compositeInteractionContentCoordinates i _ later).2
      rcases coordinates.2 with a | a | a | a <;> subst e <;>
        rcases other with z | z | z | z <;> cases z
    · exact (by decide : (8 : Nat) ≠ 4) (Sum.inl.inj (coordinates.1.symm.trans byWhole.1))

private def compositePartOrganization (p : Nat) (replace : Bool) :
    BodyOrganization featureConceptualEdgeBase Bool where
  occupant r := if r then p+12 else if replace then p+8 else p+4
  adjacent r s := !(r == s)
  rate _ := 1
  ratePositive _ := by decide

def compositePartHistory : PartScopeBridges compositeParts compositeHistory where
  Role := Bool
  componentKind _ := 1
  nestedPartOf (q p : Nat) := q = p+4
  b24NestedPartCanLeaveWithoutChangeOfComponentForm := by
    intro b p body part
    let x : Nat := p
    let sub : Nat := x + 4
    refine ⟨sub,compositePartOrganization x false,compositePartOrganization x true,
      false,rfl,rfl,?_,fun _ => rfl,⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
    change x + (8 : Nat) ≠ x + (4 : Nat)
    omega
  b24DivineIdeaOfPartHasFormalState := by
    intro _ _ _ p _ _ _ part
    have lo : (3 : Nat) ≤ p := by
      rcases part.2 with eq | eq | eq
      · exact eq.symm ▸ (by decide : (3 : Nat) ≤ 108)
      · exact eq.symm ▸ (by decide : (3 : Nat) ≤ 112)
      · exact eq.symm ▸ (by decide : (3 : Nat) ≤ 116)
    exact ⟨Sum.inl p,false,rfl,taggedFinite p lo,trivial⟩
  b24IndependentHistoryNotAvailableFromWhole := by
    intro b p j sub old new r i q part rj nested past gone same repr cause
    have b4 : b = (4 : Nat) := part.1
    subst b
    have j4 := existenceTag j 4 rj
    subst j
    have iEq := existenceTag i p repr
    subst i
    have hx : compositeHistoryInputs p := by
      rcases part.2 with e | e | e
      · exact .inr (.inr (.inl e))
      · exact .inr (.inr (.inr (.inl e)))
      · exact .inr (.inr (.inr (.inr (.inl e))))
    refine ⟨compositeHistoryPrev p,compositeHistoryPredecessorTag p q.val.1 hx cause,.inl ⟨hx,rfl⟩,?_⟩
    rintro (through | direct)
    · exact (by decide : (4 : Nat) ≠ 8) (Sum.inl.inj (compositeInteractionContentCoordinates (Sum.inl 4) _ through).1)
    · rcases part.2 with e | e | e <;> subst p <;> cases direct.2

theorem compositeActualII24II25Histories :
    (∀ p : Nat, compositeParts.bodyPartOf p (4 : Nat) →
      ∃ c : Nat, compositeHistory.requiredToExplain p c ∧
        ¬ compositeHistory.availableInIdea (Sum.inl 4) c) ∧
    (∃ c : Nat, compositeHistory.requiredToExplain (120 : Nat) c ∧
      ¬ compositeHistory.availableInIdea (Sum.inl 8) c) := by
  obtain ⟨b,j,own,primary,_,parts⟩ := compositeC.II24 compositeAffectionLayer compositeHistory compositePartHistory
    (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have b4 : b = (4 : Nat) := own.2
  have j4 : j = (Sum.inl 4 : IdeaCoordinate) := primary.1
  subst b; subst j
  refine ⟨parts,?_⟩
  exact (compositeC.II25ForAnyPercept compositeAffectionLayer compositeHistory compositeExternalHistory
    (4 : Nat) (120 : Nat) true (Sum.inl 8) ⟨rfl,.inr ⟨rfl,rfl⟩⟩ ⟨rfl,rfl⟩).2.1

theorem compositeOwnHistory : OwnBodyScopeBridges compositeAffection compositeHistory where
  b27BodyAsIndividualHasAlternativeCausalState := by
    intro b e o i joint _
    have eq : b = (4 : Nat) := joint.1
    subst b
    exact ⟨Sum.inl 4,false,rfl,taggedFinite 4 (by decide),trivial⟩
  b27AlternativeBodyExplanationNotGivenInTheAffection :=
    compositeExternalHistory.b25ExternalHistoryNotAvailableFromInteraction

def compositeClarity : ClarityVocabulary compositeHistory where
  clearAndDistinctQuaMind h i :=
    featureConceptualEdgeEpisode.divineIdeaQuaMind i h ∧ ∀ x : Nat,
      (compositeAffection.ideaInvolvesBodyNature i x ∨
        (i = (Sum.inl 8 : IdeaCoordinate) ∧ x = 108)) → AdequatelyExplains compositeHistory i x
  carriesConclusionAbout i (x : Nat) :=
    compositeAffection.ideaInvolvesBodyNature i x ∨ (i = (Sum.inl 8 : IdeaCoordinate) ∧ x = 108)

theorem compositeConfusion : ConfusionBridges compositeParts compositeAffection compositeHistory compositeClarity where
  b28BodyAndExternalInvolvementAreConclusions _ _ _ own external := ⟨.inl own,.inl external⟩
  b28ActualAffectionIncludesPartConclusions _ b _ _ i _ _ _ rep _ :=
    ⟨(108 : Nat),⟨rep.2,.inl rfl⟩,.inr ⟨rep.1,rfl⟩⟩
  b28WholeIdeaBoundsAccessiblePartPremises := by
    intro h b p j i o primary tag part qua rep c needed found
    obtain ⟨_,missing⟩ := needed.resolve_right (fun bad => by
      rcases part.2 with a | a | a <;>
        have conflict := a.symm.trans bad.1 <;> cases conflict)
    subst c
    rcases found with dated | whole
    · have co := (compositeInteractionContentCoordinates i _ dated).2
      rcases part.2 with a | a | a <;> subst p <;> rcases co with z | z | z | z <;> cases z
    · exact ((by decide : (8 : Nat) ≠ 4) (Sum.inl.inj (rep.1.symm.trans whole.1))).elim
  b28ConclusionWithoutPremiseNotClear _ _ x _ gap clear :=
    gap.2.elim (fun c ⟨need,absent⟩ => absent (clear.2 x gap.1 c need))

theorem compositeActualII27II28LimitedExplanation :
    (∃ c : Nat, compositeHistory.requiredToExplain (4 : Nat) c ∧
      ¬ compositeHistory.availableInIdea (Sum.inl 8) c) ∧
    ¬ compositeClarity.clearAndDistinctQuaMind (3 : Nat) (Sum.inl 8) := by
  have own := compositeC.II27 compositeAffectionLayer compositeHistory compositeOwnHistory
    (4 : Nat) (108 : Nat) false (Sum.inl 8) ⟨rfl,.inl ⟨rfl,rfl⟩⟩ ⟨rfl,rfl⟩
  obtain ⟨b,bOwn,each⟩ := compositeC.II28 compositeAffectionLayer compositeHistory compositePartHistory
    compositeExternalHistory compositeClarity compositeConfusion (3 : Nat) (0 : Nat) rfl trivial
    (mixedGodAt (O := Bool))
  have eq : b = (4 : Nat) := bOwn.2
  subst b
  exact ⟨own.2.1,(each (108 : Nat) false (Sum.inl 8)
    ⟨rfl,.inl ⟨rfl,rfl⟩⟩ ⟨rfl,rfl⟩ (.inl ⟨.inl rfl,rfl⟩)).2.2⟩

/-- The currently typed II.26 splice requires an existence cause.
For 120, the joint bodily episode uses an operation edge instead.
This is a regression against equating these two source relations. -/
theorem compositeII26DatedSpliceRequiresExtraExistenceEdge :
    ¬ Nonempty (EthicaClosed.ThroughIIConstitution.DatedPresentationLaws compositeC compositeAffectionLayer) := by
  rintro ⟨laws⟩
  obtain ⟨i,seen,here⟩ := compositeActualDelayedTraceAndAssociation.2.2.2.1
  have claims := laws.presentationMakesActualClaim (3 : Nat) (120 : Nat) i (true : Bool) seen here
  obtain ⟨k,tag,conn⟩ := laws.externalContentTouchesPrimaryIdea (3 : Nat) (4 : Nat) (120 : Nat)
    i (Sum.inl 4) (true : Bool) ⟨rfl,rfl⟩ (by change (120 : Nat) ≠ 4; decide) ⟨rfl,rfl⟩
      rfl seen claims
  have k120 := existenceTag k 120 tag
  subst k
  change featureConceptualEdgeBase.causes (120 : Nat) (.existence (4 : Nat)) at conn
  rcases conn with ((root | prior) | joint) | added
  · cases root
  · have bad : (120 : Nat) = 108 := prior.2
    cases bad
  · exact joint
  · rcases added.2 with a | a <;> cases a

theorem compositeReflectiveHistory : ReflectiveAdequacyBridges compositeHistory where
  b29NecessaryBodyBasisAlsoRequiredReflectively := by
    intro h b j i k c o own primary tag reg rep need
    have b4 : b = (4 : Nat) := own.2
    subst b
    have j4 : j = (Sum.inl 4 : IdeaCoordinate) := primary.1
    subst j
    rcases need with earlier | wrong
    · exact .inr ⟨rfl,earlier.2⟩
    · cases wrong.1
  b29ReflectingPreservesBodyBasisAccess := by
    intro h b j i k c o own primary tag reg rep _ access
    have i8 : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
    subst i
    have k219 := existenceTag k 219 reg
    subst k
    rcases access with mediated | body
    · exact ((by decide : (219 : Nat) ≠ 8)
        (Sum.inl.inj (compositeInteractionContentCoordinates (Sum.inl 219) c mediated).1)).elim
    · cases body.1

theorem compositeActualII29ReflectionDoesNotSupplyMissingBasis :
    ∃ c : Nat, compositeHistory.requiredToExplain (4 : Nat) c ∧
      ¬ compositeHistory.availableInIdea (Sum.inl 8) c ∧
      compositeHistory.requiredToExplain (223 : Nat) c ∧
      ¬ compositeHistory.availableInIdea (Sum.inl 219) c :=
  compositeC.II29 compositeAffectionLayer compositeHistory compositeOwnHistory compositeReflectiveHistory
    (3 : Nat) (4 : Nat) (108 : Nat) false (Sum.inl 8) (Sum.inl 4) (Sum.inl 219)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl ⟨rfl,.inl ⟨rfl,rfl⟩⟩ ⟨rfl,rfl⟩

/-- Repair the dated reading by recording the operation, not by
asserting that each external object produced the body's existence. -/
theorem compositeDatedOperationHistory
    (h b e : Nat) (i : IdeaCoordinate) (t : Bool)
    (own : featureConceptualEdgeEpisode.directMindObject h b)
    (shown : compositeImagination.presentsAsHere h e i t) :
    ∃ o : Bool, featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (false : Bool) e ∧
      featureConceptualEdgeBase.causes e (.operation b o) ∧
      compositeImagination.affectAt b e o false ∧
      featureConceptualEdgeEpisode.occurrenceRepresentedBy i b o := by
  obtain ⟨x,o,direct,joint,live,rep,see,outer⟩ := shown
  have eq : x = b := direct.2.trans own.2.symm
  subst x
  have edge := compositeAffection.b16ParticipantIsKnowledgeRelevantCause b e e o joint
    (.inr rfl) (compositeInteraction.ax1BothNaturesParticipate b e o joint).2
  refine ⟨o,.inl (.inr rfl),edge,⟨joint,.inl (.inr rfl),.inl rfl⟩,rep⟩

theorem compositeDatedOperationStillDoesNotGiveCompleteExternalExplanation
    (h b e : Nat) (i : IdeaCoordinate) (t : Bool)
    (own : featureConceptualEdgeEpisode.directMindObject h b)
    (shown : compositeImagination.presentsAsHere h e i t) :
    ∃ c : Nat, compositeHistory.requiredToExplain e c ∧ ¬ compositeHistory.availableInIdea i c := by
  obtain ⟨o,was,edge,affections,rep⟩ := compositeDatedOperationHistory h b e i t own shown
  exact (compositeC.II25ForAnyPercept compositeAffectionLayer compositeHistory compositeExternalHistory
    b e o i affections.1 rep).2.1

def compositeDurationNeeds (c x : Nat) : Prop :=
  (c = 112 ∧ (x = 4 ∨ x = 108)) ∨ (c = 124 ∧ x = 120)

def compositeDurationHistory : ExplanationScope featureConceptualEdgeEpisode where
  requiredToExplain x c := compositeHistory.requiredToExplain x c ∨ compositeDurationNeeds c x
  availableInIdea := compositeHistory.availableInIdea

private theorem compositeDesignatedOperativePredecessor
    (w : Bool) (p n : featureConceptualEdgeBase.FiniteOperativeState w)
    (prior : featureConceptualEdgeBase.FiniteOperativePredecessor w p n) :
    p.val.1 = occurrenceNext n.val.1 := by
  rcases prior.2.2 with root | step
  · have low : (3 : Nat) ≤ p.val.1 := p.property.1.2.1
    exact ((by decide : ¬ (3 : Nat) ≤ 0) (root ▸ low)).elim
  · exact step.2

private theorem compositeDurationMissing (c : Nat) (h : c = 112 ∨ c = 124) :
    ¬ compositeHistory.availableInIdea (Sum.inl 8) c := by
  rintro (percept | primary)
  · have miss := (compositeInteractionContentCoordinates (Sum.inl 8) c percept).2
    rcases h with eq | eq <;> subst c <;> rcases miss with impossible | impossible | impossible | impossible <;>
      cases impossible
  · exact (by decide : (8 : Nat) ≠ 4) (Sum.inl.inj primary.1)

def compositeDurationScope :
    EthicaClosed.ThroughIIConstitution.DurationScopeLaws compositeC compositeDurationHistory where
  needsForDuration := compositeDurationNeeds
  considersDuration i (x : Nat) := i = (Sum.inl 8 : IdeaCoordinate) ∧ (x = 4 ∨ x = 108 ∨ x = 120)
  beyondLocalHorizon _ i c := ¬ compositeHistory.availableInIdea i c
  causalHistoryContainsOutsideFactor := by
    intro w chain h i l r admiss lasts view qua steps
    have a := compositeDesignatedOperativePredecessor w (chain 1) (chain 0) (steps 0)
    have b := compositeDesignatedOperativePredecessor w (chain 2) (chain 1) (steps 1)
    have i8 : i = (Sum.inl 8 : IdeaCoordinate) := view.1
    subst i
    rcases view.2 with four | outer | secondOuter
    · have e1 : (chain 1).val.1 = (108 : Nat) := a.trans (congrArg occurrenceNext four)
      have e2 : (chain 2).val.1 = (112 : Nat) := b.trans (congrArg occurrenceNext e1)
      exact ⟨1,.inl ⟨e2,.inl four⟩,compositeDurationMissing _ (.inl e2)⟩
    · have e1 : (chain 1).val.1 = (112 : Nat) := a.trans (congrArg occurrenceNext outer)
      exact ⟨0,.inl ⟨e1,.inr outer⟩,compositeDurationMissing _ (.inl e1)⟩
    · have e1 : (chain 1).val.1 = (124 : Nat) := a.trans (congrArg occurrenceNext secondOuter)
      exact ⟨0,.inr ⟨e1,secondOuter⟩,compositeDurationMissing _ (.inr e1)⟩
  durationFactorRequiredInExplanation _ _ h := .inr h
  factorOutsideHorizonUnavailable _ _ _ _ h := h

theorem compositeActualII30II31DurationLimits :
    (∃ c : Nat, compositeDurationScope.needsForDuration c (4 : Nat) ∧
      compositeDurationHistory.requiredToExplain (4 : Nat) c ∧
      ¬ compositeDurationHistory.availableInIdea (Sum.inl 8) c) ∧
    ¬ AdequatelyExplains compositeDurationHistory (Sum.inl 8) (120 : Nat) := by
  obtain ⟨b,own,inside⟩ := compositeC.II30 compositeDurationHistory compositeDurationScope
    (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have b4 : b = (4 : Nat) := own.2
  subst b
  have duration (x : Nat) : featureConceptualEdgeEpisode.Duration x (false : Bool) false :=
    ⟨⟨.inl rfl,fun _ _ ht => .inl (.inr (ht.elim id (fun impossible => Bool.noConfusion impossible)))⟩,id⟩
  have seen := compositeActualAffectionBothBodies.2.2
  refine ⟨inside (false : Bool) (false : Bool) (Sum.inl 8) (false : Bool) (false : Bool)
    trivial trivial (duration 4) ⟨rfl,.inl rfl⟩ seen,?_⟩
  exact (compositeC.II31c compositeDurationHistory compositeDurationScope (3 : Nat) (120 : Nat)
    (false : Bool) (true : Bool) (Sum.inl 8) (false : Bool) (false : Bool)
    rfl trivial (taggedFinite 120 (by decide)) trivial trivial (duration 120)
    ⟨rfl,.inr (.inr rfl)⟩ seen).1

def compositeTruth : TruthBridges featureConceptualEdgeEpisode where
  referredToGodAsComplete i :=
    i = (Sum.inl 8 : IdeaCoordinate) ∨ featureConceptualEdgeEpisode.AdequateIdea i
  adequacyInMind i h := featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
    featureConceptualEdgeEpisode.AdequateIdea i
  positiveFormOfError x i :=
    featureConceptualEdgeBase.Exists x ∧
      ¬ featureConceptualEdgeBase.agreesWith i (featureConceptualEdgeBase.ideatum i)
  b32DivineIdeaHasScopedCausalMatch := fun _ _ =>
    ⟨(0 : Nat),(Sum.inl 0 : IdeaCoordinate),rfl,.inl (.inl (.inl rfl))⟩
  b32DivineMatchedOrderYieldsAgreement := fun _ _ _ _ _ _ => trivial
  b32AgreementIsSufficientForTruthOnDivineScope := fun _ _ _ => trivial
  b33PositiveErrorWouldHaveActualMode := fun _ _ h => h.1
  b33AdmitPositiveCandidateToCompleteGodScope := fun _ _ _ _ _ _ h => (h.2 trivial).elim
  b33ErrorFormDisagreesWithItsObject := fun _ _ h => h.2
  b34AdequateQuaMindBelongsToCompleteScope := fun _ _ _ adequate _ => .inr adequate

def compositeFalsePresence (i : IdeaCoordinate) (h : Nat) : Prop :=
  compositeImagination.presentsAsHere h (120 : Nat) i (true : Bool) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (120 : Nat)

def compositeJudgment : ErrorVocabulary featureConceptualEdgeEpisode compositeTruth where
  judgmentFalseIn := compositeFalsePresence
  totalIgnoranceIn i h := ¬ featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i
  requiredCorrectiveIdea i k := i = (Sum.inl 8 : IdeaCoordinate) ∧
    k = (Sum.inl 120 : IdeaCoordinate)
  particularMindView i h := i = (Sum.inl 8 : IdeaCoordinate) ∧ h = (3 : Nat)
  judgmentUsesCompleteScope i h := i = (Sum.inr 4 : IdeaCoordinate) ∧ h = (3 : Nat)

/-- A presentational judgment and the positive image that supports it
have different truth conditions. The correction concerns body 120,
not the body's real modification recorded by the occurrence idea. -/
private theorem compositeFalsePresenceScope (i : IdeaCoordinate) (h : Nat)
    (bad : compositeFalsePresence i h) :
    i = Sum.inl 8 ∧ h = 3 ∧ featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i := by
  obtain ⟨b,o,own,joint,live,rep,seen,outer⟩ := bad.1
  exact ⟨rep.1,own.1,seen⟩

private theorem compositeCorrectionNotPerceived (h : Nat) :
    ¬ featureConceptualEdgeEpisode.perceivesOccurrenceIdea h (Sum.inl 120) := by
  rintro (old | reflected)
  · rcases old.1 with z | z | z | z | z <;> cases z
  · rcases reflected.1 with z | z <;> cases z

theorem compositeJudgmentBridges : ErrorBridges featureConceptualEdgeEpisode compositeJudgment where
  b35FalsityPartition := by
    intro i h bad
    obtain ⟨eq,who,seen⟩ := compositeFalsePresenceScope i h bad
    exact .inr (.inr ⟨seen,Sum.inl 120,⟨eq,rfl⟩,compositeCorrectionNotPerceived h⟩)
  b35FalseJudgmentNotPureIgnorance := by
    intro i h bad ignorant
    exact ignorant (compositeFalsePresenceScope i h bad).2.2
  b36CompleteJudgmentUsesDivineIdea := by
    intro i h full
    have eq : i = (Sum.inr 4 : IdeaCoordinate) := full.1
    subst i
    exact .inr (fun _ _ => .inl ⟨fun z => Sum.noConfusion z,fun z => Sum.noConfusion z⟩)
  b36TrueIdeaInCompleteJudgmentExcludesFalsity := by
    intro i h full _ bad
    exact Sum.noConfusion (full.1.symm.trans (compositeFalsePresenceScope i h bad).1)
  b36NonDivineFalseJudgmentUsesParticularScope := by
    intro i h bad _
    exact ⟨(compositeFalsePresenceScope i h bad).1,(compositeFalsePresenceScope i h bad).2.1⟩

theorem compositeActualFalsePresence :
    compositeJudgment.judgmentFalseIn (Sum.inl 8) (3 : Nat) := by
  obtain ⟨i,seen,presentation⟩ := compositeActualDelayedTraceAndAssociation.2.2.2.1
  have saved := presentation
  obtain ⟨b,o,own,joint,live,rep,_,_⟩ := presentation
  have eq : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  subst i
  exact ⟨saved,compositeActualDelayedTraceAndAssociation.2.1⟩

theorem compositeActualII32ToII36TruthAndError :
    featureConceptualEdgeBase.isTrueIdea (Sum.inl 8) ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inr 4) ∧
    (¬ ∃ x i, compositeTruth.positiveFormOfError x i) ∧
    IncompleteJudgment featureConceptualEdgeEpisode compositeJudgment (Sum.inl 8) (3 : Nat) ∧
    compositeJudgment.particularMindView (Sum.inl 8) (3 : Nat) := by
  have agree := compositeC.II32 compositeTruth (Sum.inl 8) (.inl rfl)
  have seen : featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    .inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩
  have adequate := featureActualMindDerivesAnotherEssenceAndActs.2.2.2.2.2.1
  have trueNotion := compositeC.II34 compositeTruth (3 : Nat) (Sum.inr 4) rfl trivial seen adequate ⟨seen,adequate⟩
  obtain ⟨_,incomplete⟩ := compositeC.II35 compositeTruth compositeJudgment compositeJudgmentBridges
    (Sum.inl 8) (3 : Nat) compositeActualFalsePresence
  have invariant := compositeC.II36 compositeTruth compositeJudgment compositeJudgmentBridges
    (Sum.inl 8) (Sum.inr 4) (3 : Nat) (0 : Nat) (mixedGodAt (O := Bool)) trivial trivial
    compositeActualFalsePresence ⟨rfl,rfl⟩ (false : Bool) (true : Bool) trivial trivial trivial
  exact ⟨agree.2,trueNotion,compositeC.II33 compositeTruth,incomplete,invariant.2.2.1⟩

def compositeCommon : CommonalityVocabulary featureConceptualEdgeEpisode where
  hasFeature (a x : Nat) := a = 4 ∧ occurrenceAssigned x 1
  partOf p x := p = x ∨ compositeParts.bodyPartOf p x
  featureConceivedWhenBearerIs _ _ _ has _ _ :=
    .inr (fun eq => (by decide : (3 : Nat) ≠ 4) (eq.symm.trans has.1))

theorem compositeSharedBodyFeature :
    CommonInFamily featureConceptualEdgeEpisode compositeCommon featureConceptualEdgeEpisode.Body (4 : Nat) := by
  have bodyOwn (x : Nat) (h : featureConceptualEdgeEpisode.Body x) : occurrenceAssigned x 1 := by
    obtain ⟨_,_,a,_,_,ea,xa,_⟩ := h
    have one : a = (1 : Nat) := ea
    subst a
    exact xa
  refine ⟨fun x bx => ⟨rfl,bodyOwn x bx⟩,?_⟩
  intro x p bx px
  rcases px with equal | borrowed
  · subst p; exact Iff.rfl
  · have partOne : occurrenceAssigned p 1 := by
      rcases borrowed.2 with eq | eq | eq <;> subst p <;> exact ⟨by decide,rfl⟩
    exact ⟨fun _ => ⟨rfl,bodyOwn x bx⟩,fun _ => ⟨rfl,partOne⟩⟩

private theorem compositeCommonSeedAdequate :
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4) :=
  fun _ _ => .inl ⟨fun h => Sum.noConfusion h,fun h => Sum.noConfusion h⟩

def compositeNotion : CommonNotionBridges featureConceptualEdgeEpisode compositeCommon compositeAffection where
  isIdeaOfFeature i a := i = (Sum.inr 4 : IdeaCoordinate) ∧ a = (4 : Nat)
  actsThroughFeature b e o a := compositeMotion.jointlyDeterminesEffect b e o ∧ a = (4 : Nat)
  preservesFeatureMark i a _ := i = (Sum.inl 8 : IdeaCoordinate) ∧ a = (4 : Nat)
  extensionFeature _ := (4 : Nat)
  b38InvariantFeatureCarriedInThisAffection _ _ _ _ _ _ _ _ _ relevant repr _ _ _ _ :=
    ⟨repr.1,relevant.2⟩
  b38ProjectionOfFeaturePreservesAccessAndMarks := by
    intro h i a seen marks
    have who : h = (3 : Nat) := seen.elim And.right And.right
    have k := marks (Sum.inl 0 : IdeaCoordinate) trivial
    exact ⟨Sum.inr 4,⟨rfl,k.2⟩,.inl ⟨.inr (.inr (.inr (.inl rfl))),who⟩,
      fun mark real _ => compositeCommonSeedAdequate mark real⟩
  b38cSharedExtensionGivesPartWholeFeature _ _ _ := compositeSharedBodyFeature
  b38cAccessToAnAffectionThroughThisExtension := by
    intro h b a human own body extended assigned
    have b4 : b = (4 : Nat) := own.2
    subst b
    have joint : compositeMotion.jointlyDeterminesEffect (4 : Nat) (108 : Nat) false := ⟨rfl,.inl ⟨rfl,rfl⟩⟩
    exact ⟨(108 : Nat),false,compositeBodyAt 108 (by decide) rfl,joint,rfl,⟨joint,rfl⟩⟩

def compositeCommonLayer : EthicaClosed.ThroughIIConstitution.CommonKnowledgeLayer compositeC compositeAffectionLayer where
  common := compositeCommon
  recognition := compositeNotion
  asCommon h a i := h = (3 : Nat) ∧ a = (4 : Nat) ∧ i = (Sum.inr 4 : IdeaCoordinate)
  sharedFeatureConceptionRetainsItsMarks := by
    intro h a k i mark common _ _ _ real _
    have eq : i = (Sum.inr 4 : IdeaCoordinate) := common.2.2
    subst i
    exact compositeCommonSeedAdequate mark real

def compositeActualDerivation : DerivationBridges featureConceptualEdgeEpisode where
  followsInMind := featureDerivation.followsInMind
  followsQuaMind := featureDerivation.followsQuaMind
  b40ScopedDerivation _ _ _ d _ := d
  b40ConclusionRemainsInMind _ _ _ d := .inl ⟨.inr (.inr (.inr (.inr d.2.1))),d.2.2⟩
  b40IntrinsicMarksPreserved _ _ _ d _ _ _ := .inl ⟨
    fun wrong => Sum.noConfusion (d.2.1.symm.trans wrong),
    fun wrong => Sum.noConfusion (d.2.1.symm.trans wrong)⟩

theorem compositeActualII39II40CommonNotion :
    ¬ AdequatelyExplains compositeHistory (Sum.inl 8) (120 : Nat) ∧
    compositeNotion.isIdeaOfFeature (Sum.inr 4) (4 : Nat) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 6) := by
  have joint : compositeMotion.jointlyDeterminesEffect (4 : Nat) (120 : Nat) true := ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  have external := compositeBodyAt 120 (by decide) rfl
  obtain ⟨i,k,rep,seen,lacks,notion,knows,adequate⟩ :=
    compositeC.II39WithIncompleteExternalExplanation compositeAffectionLayer compositeCommonLayer compositeHistory
      compositeExternalHistory featureConceptualEdgeEpisode.Body (4 : Nat) (3 : Nat) (0 : Nat)
      (4 : Nat) (120 : Nat) true rfl trivial (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩ external
      compositeSharedBodyFeature featureOwnBody external joint ⟨joint,rfl⟩
  have i8 : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  have k4 : k = (Sum.inr 4 : IdeaCoordinate) := notion.1
  subst i; subst k
  exact ⟨lacks,notion,compositeC.II40 compositeActualDerivation (3 : Nat) [Sum.inr 4] (Sum.inr 6)
    rfl trivial ⟨rfl,rfl,rfl⟩ (fun p mem => (List.mem_singleton.mp mem).symm ▸ ⟨knows,adequate⟩)⟩

/-- The present intrinsic-case vocabulary may remove the human
mind, but not the actual body. II.37 requires an additional
conceptual separation, not just commonality across the family. -/
theorem compositeII37BodySeparabilityIsAbsent :
    ¬ ConceptCanBeSeparatedInsideFamily featureConceptualEdgeEpisode featureConceptualEdgeEpisode.Body (4 : Nat) := by
  rintro ⟨w,_,_,_,_,_,absent⟩
  exact absent (.inr (by decide : (4 : Nat) ≠ 3))

/-- Three II.49 scholium readings of the same delayed appearance.
A context records only the ideas joined in this act, not all ideas
accessible to the subject. Recognized insufficiency is not the
same as obtaining an operative idea of exclusion. -/
structure JointPresentationContext where
  conjoined : List IdeaCoordinate
  recognizedIncompleteness :
    Option (PLift (IncompleteJudgment featureConceptualEdgeEpisode compositeJudgment (Sum.inl 8) (3 : Nat)))

def JointPresentationContext.excludesHere (c : JointPresentationContext) : Prop :=
  ∃ k ∈ c.conjoined,
    compositeJudgment.requiredCorrectiveIdea (Sum.inl 8) k ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (120 : Nat)

inductive ContextualResponse where
  | positive
  | negative
  | suspended
  deriving DecidableEq

/-- This is an explicit operational reading of the scholium,
not the assertion that an image token equals a volition token.
The evidence of absence must be joined in this act. -/
def ContextualReading (c : JointPresentationContext) (r : ContextualResponse) : Prop :=
  compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) true ∧
  match r with
  | .positive => ¬ c.excludesHere ∧ c.recognizedIncompleteness.isNone = true
  | .negative => c.excludesHere
  | .suspended => ¬ c.excludesHere ∧ c.recognizedIncompleteness.isSome = true

theorem compositeII49ScholiumThreeContexts :
    let bare : JointPresentationContext := ⟨[],none⟩
    let corrected : JointPresentationContext := ⟨[Sum.inl 120],none⟩
    let doubtful : JointPresentationContext := ⟨[Sum.inl 219],some ⟨compositeActualII32ToII36TruthAndError.2.2.2.1⟩⟩
    ContextualReading bare .positive ∧ ¬ ContextualReading bare .negative ∧
    ContextualReading corrected .negative ∧ ¬ ContextualReading corrected .positive ∧
    ContextualReading doubtful .suspended ∧ ¬ ContextualReading doubtful .negative := by
  dsimp only
  have appearance := compositeActualFalsePresence.1
  have absence := compositeActualFalsePresence.2
  have noBare : ¬ JointPresentationContext.excludesHere ⟨[],none⟩ := by
    rintro ⟨k,hk,_⟩
    exact List.not_mem_nil hk
  have corrected : JointPresentationContext.excludesHere ⟨[Sum.inl 120],none⟩ :=
    ⟨Sum.inl 120,by simp,⟨rfl,rfl⟩,absence⟩
  have noDoubtExclusion : ¬ JointPresentationContext.excludesHere
      ⟨[Sum.inl 219],some ⟨compositeActualII32ToII36TruthAndError.2.2.2.1⟩⟩ := by
    rintro ⟨k,hk,eq,_⟩
    have impossible := Sum.inl.inj ((List.mem_singleton.mp hk).symm.trans eq.2)
    contradiction
  exact ⟨⟨appearance,noBare,rfl⟩,fun d => noBare d.2,⟨appearance,corrected⟩,
    fun d => d.2.1 corrected,⟨appearance,noDoubtExclusion,rfl⟩,fun d => noDoubtExclusion d.2⟩

/-- The same episode supplies fragmentary sensation and, separately,
a rational derivative from a common notion. The third route is
not yet instantiated by this segment of the model. -/
def compositeKnowledgeRoutes : KnowledgeRoutes featureConceptualEdgeEpisode where
  learnedFromFragmentarySensation h i :=
    compositeImagination.presentsAsHere h (120 : Nat) i true
  learnedFromSigns _ _ := False
  learnedFromCommonNotions h i := ∃ ps,
    compositeActualDerivation.followsInMind ps i h ∧
    ∀ p ∈ ps, compositeCommonLayer.asCommon h (4 : Nat) p
  proceedsFromAdequateAttributeEssence _ _ := False
  distinguishesBy h i := (∃ ps,
    compositeActualDerivation.followsInMind ps i h ∧
    ∀ p ∈ ps, compositeCommonLayer.asCommon h (4 : Nat) p) ∧
    featureConceptualEdgeEpisode.AdequateIdea i

private theorem compositeSecondKindData (h : Nat) (i : IdeaCoordinate)
    (p : IsKind featureConceptualEdgeEpisode compositeKnowledgeRoutes h i .second) :
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧ featureConceptualEdgeEpisode.AdequateIdea i := by
  obtain ⟨ps,derivation,common⟩ := p
  obtain ⟨_,ri,rh⟩ := derivation
  subst h; subst i
  exact compositeActualII39II40CommonNotion.2.2

theorem compositeKnowledgeBridges :
    KnowledgeKindBridges featureConceptualEdgeEpisode compositeKnowledgeRoutes compositeTruth compositeJudgment where
  b41IncompleteFalseJudgmentArisesFromFirstOrigin _ _ bad _ := .inl bad.1
  b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea := by
    intro h i route
    rcases route with second | third
    · obtain ⟨seen,adequate⟩ := compositeSecondKindData h i second
      exact ⟨seen,adequate,seen,adequate⟩
    · exact False.elim third
  b42DiscriminationRequiresAdequateAssessment _ _ d := d.2
  b42AdequateDiscriminationExhaustsRationalAndIntuitiveRoutes _ _ d _ := .inl d.1
  b42NoFirstOriginAloneSuffices := by
    intro h i route _ adequate
    rcases route with appearance | signs
    · obtain ⟨b,o,own,joint,live,rep,seen,outer⟩ := appearance
      have eq : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
      subst i
      exact featureProjectionFromThisAffection.1 adequate
    · exact False.elim signs

theorem compositeActualII41II42DistinctRoutes :
    IsKind featureConceptualEdgeEpisode compositeKnowledgeRoutes (3 : Nat) (Sum.inl 8) .first ∧
    ¬ compositeKnowledgeRoutes.distinguishesBy (3 : Nat) (Sum.inl 8) ∧
    IsKind featureConceptualEdgeEpisode compositeKnowledgeRoutes (3 : Nat) (Sum.inr 6) .second ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inr 6) ∧
    compositeKnowledgeRoutes.distinguishesBy (3 : Nat) (Sum.inr 6) := by
  have II41 := compositeC.II41 compositeTruth compositeJudgment compositeJudgmentBridges
    compositeKnowledgeRoutes compositeKnowledgeBridges (3 : Nat) rfl trivial
  have first := (II41 (Sum.inl 8)).1 compositeActualFalsePresence
  have noSecond : ¬ (IsKind featureConceptualEdgeEpisode compositeKnowledgeRoutes (3 : Nat) (Sum.inl 8) .second ∨
      IsKind featureConceptualEdgeEpisode compositeKnowledgeRoutes (3 : Nat) (Sum.inl 8) .third) := by
    rintro (second | third)
    · obtain ⟨_,derivation,_⟩ := second
      exact Sum.noConfusion derivation.2.1
    · exact False.elim third
  have II42 := compositeC.II42 compositeTruth compositeJudgment compositeKnowledgeRoutes
    compositeKnowledgeBridges (3 : Nat) (Sum.inl 8)
  have second : IsKind featureConceptualEdgeEpisode compositeKnowledgeRoutes (3 : Nat) (Sum.inr 6) .second :=
    ⟨[Sum.inr 4],⟨rfl,rfl,rfl⟩,fun p mem => ⟨rfl,rfl,List.mem_singleton.mp mem⟩⟩
  exact ⟨first,II42.2 first noSecond,second,(II41 (Sum.inr 6)).2 (.inl second),
    second,compositeActualII39II40CommonNotion.2.2.2⟩


/-- The witnessed rational derivative has an essence target.
The current II.44 existence-target wrapper cannot be applied to
that token without changing scope; it does not exhaust reason. -/
theorem compositeII44ActualReasonedIdeaHasEssenceTarget :
    IsKind featureConceptualEdgeEpisode compositeKnowledgeRoutes (3 : Nat) (Sum.inr 6) .second ∧
    featureConceptualEdgeBase.ideatum (Sum.inr 6) = .essence (6 : Nat) ∧
    ¬ ∃ x, featureConceptualEdgeBase.ideatum (Sum.inr 6) = .existence x := by
  exact ⟨compositeActualII41II42DistinctRoutes.2.2.1,rfl,by
    rintro ⟨x,h⟩
    exact EthicaTarget.noConfusion h⟩

def compositeEssenceLaws : EssenceInvolvementBridges featureConceptualEdgeEpisode where
  representsActualEssence := featureEssenceLaws.representsActualEssence
  involvesAttributeConcept := featureEssenceLaws.involvesAttributeConcept
  involvesEternalInfiniteDivineEssence := featureEssenceLaws.involvesEternalInfiniteDivineEssence
  b45ActualModeHasAttributedEssenceIdea := featureEssenceLaws.b45ActualModeHasAttributedEssenceIdea
  b45KnowledgeOfEffectUnderAttributeInvolvesAttribute := by
    intro g x a i eq essence formal _
    obtain ⟨_,t,te,ta⟩ := formal
    have q : x = t := EthicaTarget.existence.inj te
    subst t
    exact ⟨x,eq,ta⟩
  b45AttributeConveysDivineEssence := featureEssenceLaws.b45AttributeConveysDivineEssence

def compositeDivineKnowledge :
    DivineKnowledgeBridges featureConceptualEdgeEpisode compositeEssenceLaws
      compositeCommon compositeAffection compositeNotion where
  divineEssenceFeature _ := (4 : Nat)
  b46EssenceIsCommonAtBothScales _ _ _ := compositeSharedBodyFeature
  b47AccessibleConcreteAffection := by
    intro h b g human direct own hg
    have hb : b = (4 : Nat) := direct.2
    subst b
    exact ⟨(120 : Nat),true,compositeBodyAt 120 (by decide) rfl,⟨rfl,.inr ⟨rfl,rfl⟩⟩,rfl⟩
  b46AffectionPreservesDivineAspect _ _ _ _ _ _ _ joint := ⟨joint,rfl⟩

/-- II.45–47 along the delayed body's actual percept: the
primary idea is not a direct percept, yet its attributed essence
route has the same adequate common feature as the occurrence.
Adequacy of the common feature does not recover the missing
explanation of the external individual. -/
theorem compositeActualII45ToII47DivineAspect :
    compositeEssenceLaws.involvesAttributeConcept (Sum.inl 4) (1 : Nat) ∧
    compositeEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 4) (0 : Nat) ∧
    compositeNotion.isIdeaOfFeature (Sum.inr 4) (compositeDivineKnowledge.divineEssenceFeature (0 : Nat)) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4) ∧
    ¬ AdequatelyExplains compositeHistory (Sum.inl 8) (120 : Nat) := by
  obtain ⟨b,j,e,o,i,k,own,primary,joint,rep,seen,divine,feature,seenK,adequate⟩ :=
    compositeC.II47 compositeMotion compositeInteraction compositeAffection compositeEssenceLaws
      compositeCommon compositeNotion compositeDivineKnowledge (3 : Nat) (0 : Nat) rfl trivial
      (mixedGodAt (O := Bool))
  have jeq : j = (Sum.inl 4 : IdeaCoordinate) := primary.1
  have keq : k = (Sum.inr 4 : IdeaCoordinate) := feature.1
  subst j; subst k
  obtain ⟨a,ga,xa,formal,concept,_⟩ := compositeC.II45 compositeEssenceLaws
    (0 : Nat) (4 : Nat) (Sum.inl 4) (mixedGodAt (O := Bool)) (taggedFinite 4 (by decide)) rfl
  have ae : a = (1 : Nat) := xa.2
  subst a
  exact ⟨concept,divine,feature,seenK,adequate,compositeActualII39II40CommonNotion.1⟩

/-- The stock II.49 bridge, applied to every concept of this
mind, is inconsistent with the model's coarse intrinsic cases:
two different idea modes survive in precisely the same cases.
This is not a refutation of constitutive judgment; it identifies
the required change to the dependence relation or the bridge. -/
theorem compositeII49UnrestrictedVolitionBridgeImpossible :
    ¬ Nonempty (VolitionBridges featureConceptualEdgeEpisode) := by
  rintro ⟨V⟩
  have first : featureConceptualEdgeEpisode.IdeaOfMind (Sum.inr 4) (3 : Nat) :=
    ⟨rfl,rfl,rfl,rfl⟩
  have second : featureConceptualEdgeEpisode.IdeaOfMind (Sum.inr 6) (3 : Nat) :=
    ⟨rfl,rfl,rfl,rfl⟩
  have bundled := V.b49ConceptHasConstitutiveJudgment (3 : Nat) (Sum.inr 4) first
  have both : featureConceptualEdgeEpisode.EssentialByDoubleDependence
      (featureConceptualEdgeEpisode.ideaMode (Sum.inr 4))
      (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6)) := by
    intro w hw
    have equivalence : (w = false ∨ (106 : Nat) ≠ 3) ↔ (w = false ∨ (104 : Nat) ≠ 3) :=
      ⟨fun _ => .inr (by decide),fun _ => .inr (by decide)⟩
    exact ⟨equivalence,equivalence⟩
  exact (by decide : (104 : Nat) ≠ 106)
    (V.b49ConstitutiveActNotAnExtraMode _ _ _ bundled second both)

/-- II.48's causal subargument is already available in the
global II.9 chain, separately from the inconsistent II.49 bridge.
It keeps the formal idea-mode distinct from represented body 4. -/
theorem compositeII48ConstitutiveOperationChain :
    let z : OperativeIdeaState featureConceptualEdgeEpisode featureConceptualEdgeBase.actualCase :=
      ⟨(Sum.inl 4,false),⟨(4 : Nat),rfl,taggedFinite 4 (by decide)⟩,trivial⟩
    featureConceptualEdgeEpisode.ideaMode z.val.1 ≠ (4 : Nat) ∧
      ∃ seq : Nat → OperativeIdeaState featureConceptualEdgeEpisode featureConceptualEdgeBase.actualCase,
        seq 0 = z ∧ ∀ n, FormalIdeaPredecessor featureConceptualEdgeEpisode
          featureConceptualEdgeBase.actualCase (seq (n + 1)) (seq n) := by
  dsimp only
  exact ⟨by change (223 : Nat) ≠ 4; decide,(compositeC.toThroughII.II09WithFormalRole compositeC.finiteIdeas
    (0 : Nat) (mixedGodAt (O := Bool)) _ compositeC.toThroughII.I.property.b13ActualCaseAdmissible _).2⟩


/-- The II.48 conclusion at the actual operation survives even
though the old package combining II.48 and II.49 cannot inhabit
this model. Independence here means absence of a distinct
determiner for the chosen primary idea, not lack of its ideatum. -/
theorem compositeII48WithoutII49Bridges :
    ¬ (∀ p : Nat, p ≠ featureConceptualEdgeEpisode.ideaMode (Sum.inl 4) →
      ¬ featureConceptualEdgeBase.determinesThis p
        (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4)) false) ∧
    (∃ b, featureConceptualEdgeEpisode.directMindObject (3 : Nat) b ∧
      featureConceptualEdgeBase.ideatum (Sum.inl 4) = .existence b) ∧
    ¬ Nonempty (VolitionBridges featureConceptualEdgeEpisode) := by
  let independent : Nat → Bool → Prop := fun _ o =>
    ∀ p : Nat, p ≠ featureConceptualEdgeEpisode.ideaMode (Sum.inl 4) →
      ¬ featureConceptualEdgeBase.determinesThis p
        (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4)) o
  obtain ⟨notIndependent,b,z,own,primary,_,tag,_,_⟩ :=
    compositeC.II48ForDeterminateWilling independent (3 : Nat) (0 : Nat) false
      rfl trivial (mixedGodAt (O := Bool)) (fun _ _ => trivial) (by
        intro i p primary ind
        have eq : i = (Sum.inl 4 : IdeaCoordinate) := primary.1
        subst i
        exact ind p)
  have eq : z.val.1 = (Sum.inl 4 : IdeaCoordinate) := primary.1
  rw [eq] at tag
  exact ⟨notIndependent,⟨b,own,tag⟩,compositeII49UnrestrictedVolitionBridgeImpossible⟩

/-- II.43 at the actual second-kind inference. Existence of
the reflective idea is derived from the finite bearer, while
its access is supplied by the enlarged (but still finite)
perception scope. No closure under arbitrary reflection is used. -/
theorem compositeActualII43ScopedRationalReflection :
    ∃ k, featureConceptualEdgeBase.ideatum k =
      .existence (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6)) ∧
      featureConceptualEdgeBase.FiniteDeterminate (featureConceptualEdgeEpisode.ideaMode k) ∧
      featureConceptualEdgeBase.InGod (0 : Nat) (featureConceptualEdgeEpisode.ideaMode k) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧
      featureConceptualEdgeEpisode.AdequateIdea k ∧ featureConceptualEdgeBase.isTrueIdea k ∧
      k ≠ (Sum.inr 6 : IdeaCoordinate) := by
  obtain ⟨k,target,finite,within⟩ := compositeC.reflectionOfActualFiniteMode
    (0 : Nat) (mixedGodAt (O := Bool)) (Sum.inr 6) (taggedFinite 106 (by decide))
  have k106 : k = (Sum.inl 106 : IdeaCoordinate) := existenceTag k 106 target
  subst k
  have seen : featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 106) :=
    .inr ⟨.inr rfl,rfl⟩
  have adequate : featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 106) :=
    fun _ _ => .inl ⟨fun e => (by decide : (106 : Nat) ≠ 3) (Sum.inl.inj e),fun e => (by decide : (106 : Nat) ≠ 8) (Sum.inl.inj e)⟩
  have trueReflection := compositeC.II34 compositeTruth (3 : Nat) (Sum.inl 106) rfl trivial
    seen adequate ⟨seen,adequate⟩
  exact ⟨Sum.inl 106,target,finite,within,seen,adequate,trueReflection,by intro bad; cases bad⟩

/-- An assertive act is indexed by its own perceived conceptual
bearer, not by every other bearer with the same intrinsic profile.
This is a scoped reconstruction of II.49, not the original
unrestricted VolitionBridges clause. -/
structure PerceivedConceptualAct (h : Nat) where
  concept : IdeaCoordinate
  conceptual : featureConceptualEdgeEpisode.IdeaOfMind concept h
  accessible : featureConceptualEdgeEpisode.perceivesOccurrenceIdea h concept

def PerceivedConceptualAct.formalMode {h : Nat} (a : PerceivedConceptualAct h) : Nat :=
  featureConceptualEdgeEpisode.ideaMode a.concept

/-- Cross-act identity can only follow from sharing the same
formal mode. This uses the already established injectivity of
the global mode mapping, not a new identity bridge. -/
theorem compositeII49ScopedConceptIndividuation (h : Nat) (a b : PerceivedConceptualAct h) :
    a.formalMode = b.formalMode ↔ a = b := by
  constructor
  · intro eq
    have common := occurrenceModeInjective (show occurrenceMode a.concept = occurrenceMode b.concept from eq)
    cases a; cases b
    cases common
    rfl
  · rintro rfl
    rfl

def compositeII49FirstAct : PerceivedConceptualAct (3 : Nat) :=
  ⟨Sum.inr 4,⟨rfl,rfl,rfl,rfl⟩,.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩⟩

def compositeII49SecondAct : PerceivedConceptualAct (3 : Nat) :=
  ⟨Sum.inr 6,⟨rfl,rfl,rfl,rfl⟩,compositeActualII39II40CommonNotion.2.2.1⟩

theorem compositeII49TwoDistinctActsInSameSubject :
    featureConceptualEdgeEpisode.EssentialByDoubleDependence
      compositeII49FirstAct.formalMode compositeII49SecondAct.formalMode ∧
      compositeII49FirstAct ≠ compositeII49SecondAct := by
  constructor
  · intro w hw
    have same : (w = false ∨ (106 : Nat) ≠ 3) ↔ (w = false ∨ (104 : Nat) ≠ 3) :=
      ⟨fun _ => .inr (by decide),fun _ => .inr (by decide)⟩
    exact ⟨same,same⟩
  · intro eq
    exact (by decide : (104 : Nat) ≠ 106) (congrArg PerceivedConceptualAct.formalMode eq)

/-- I.4 agrees that these are distinct modes, even though D2's
    admissible existence and conception tests agree for them. -/
theorem compositeII49D2AgreementDoesNotSupplyI04Agreement :
    featureConceptualEdgeEpisode.EssentialByDoubleDependence
      compositeII49FirstAct.formalMode compositeII49SecondAct.formalMode ∧
    featureConceptualEdgeBase.AffectionProfile compositeII49FirstAct.formalMode
      .isThisMode (104 : Nat) (0 : Nat) ∧
    ¬ featureConceptualEdgeBase.AffectionProfile compositeII49SecondAct.formalMode
      .isThisMode (104 : Nat) (0 : Nat) := by
  obtain ⟨g,hg,each⟩ := EthicaPartI.Extended.I25c featureExtendedI
  have zero : g = (0 : Nat) := hg.1.1
  subst g
  obtain ⟨mode,_,_,_,_⟩ := each (104 : Nat) trivial (by change (104 : Nat) ≠ 0; decide)
  exact ⟨compositeII49TwoDistinctActsInSameSubject.1,⟨hg.1,mode,rfl⟩,
    fun wrong => (by decide : (106 : Nat) ≠ 104) wrong.2.2⟩

def compositeAffect : EthicaPartIII.Vocabulary featureConceptualEdgeEpisode where
  causallyContributes h e := featureConceptualEdgeBase.EffectFollowsFromNature h e ∨ e = Nat.succ (Nat.succ h)
  clearFromCauseAlone := featureConceptualEdgeBase.EffectFollowsFromNature
  effectIn := featureAffect.effectIn
  isBodilyModificationOf := featureAffect.isBodilyModificationOf
  ideaOfModification := featureAffect.ideaOfModification
  capacityAt := featureAffect.capacityAt
  supportsExercise := featureAffect.supportsExercise
  impedesExercise := featureAffect.impedesExercise
  bodilyChangeBetween := featureAffect.bodilyChangeBetween
  preservesTrace := featureAffect.preservesTrace
  preservesImage := featureAffect.preservesImage

/-- The transition from II to III preserves the same subject,
the rational idea and its formal mode. A formal-mode effect
105 of the input idea's bearer is not the mind's act 106. -/
theorem compositeActualII40AndIII01Scope :
    compositeActualDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
    compositeAffect.Acts (3 : Nat) (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6)) ∧
    compositeAffect.Suffers (3 : Nat) (5 : Nat) ∧
    featureConceptualEdgeBase.EffectFollowsFromNature
      (featureConceptualEdgeEpisode.ideaMode (Sum.inr 4)) (105 : Nat) ∧
    ¬ compositeAffect.Acts (3 : Nat) (105 : Nat) := by
  have old := featureActualMindDerivesAnotherEssenceAndActs
  have actualAction : compositeAffect.Acts (3 : Nat) (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6)) := by
    exact old.2.2.2.2.2.2.2.2.1
  have actualPassion : compositeAffect.Suffers (3 : Nat) (5 : Nat) := by
    exact old.2.2.2.2.2.2.2.2.2
  have formal : featureConceptualEdgeBase.EffectFollowsFromNature
      (featureConceptualEdgeEpisode.ideaMode (Sum.inr 4)) (105 : Nat) :=
    .inr ⟨rfl,.inr ⟨by decide,rfl⟩⟩
  refine ⟨old.1,actualAction,actualPassion,formal,?_⟩
  rintro ⟨root | finite,_⟩
  · exact (by decide : (3 : Nat) ≠ 0) root.1
  · rcases finite.2 with prior | next
    · rcases prior with step | special
      · exact (by decide : (105 : Nat) ≠ 4) step.2
      · exact (by decide : (105 : Nat) ≠ 106) special.2
    · exact (by decide : (105 : Nat) ≠ 7) next.2

/-- A direct identification of each formal effect with the
mental output is too strong on the shared model. The witness
uses an actual adequate idea within this mind, not arbitrary data. -/
theorem compositeIII01DirectAgencyBridgeImpossible :
    ¬ Nonempty (EthicaPartIII.AgencyBridges featureConceptualEdgeEpisode compositeAffect) := by
  rintro ⟨laws⟩
  have qua : featureConceptualEdgeEpisode.divineIdeaQuaMind (Sum.inr 4) (3 : Nat) :=
    .inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩
  have direct := laws.b01EffectOfIdeaModeIsSameMentalEffect _ _ _ qua
    compositeActualII40AndIII01Scope.2.2.2.1
  have adequate := laws.b01AdequateIdeaSufficesInMind _ _ qua compositeCommonSeedAdequate
  exact compositeActualII40AndIII01Scope.2.2.2.2
    (laws.b01SufficiencyTransfersToSameEffect _ _ _ direct adequate)

def compositeConatus : EthicaPartIII.ConatusVocabulary compositeAffect where
  remainsWithin c x := c = x ∨ extraBodyConstituents c (.existence x)
  destroys c x := (3 : Nat) ≤ x ∧ x ≠ (4 : Nat) ∧ x ≠ (8 : Nat) ∧ c = occurrenceNext x
  definitionAffirmsNature := featureConceptualEdgeBase.Exists
  cooccursInBearer c x b := c = b ∧ x = b
  opposes x c := Nat.lt x c ∧ c = occurrenceNext x
  tendsToPersist x := x ≠ (0 : Nat) ∧ ∃ y, featureConceptualEdgeBase.EffectFollowsFromNature x y
  effectOfActualEssence := featureConceptualEdgeBase.EffectFollowsFromNature
  effectOfPersistence x y := x ≠ (0 : Nat) ∧ featureConceptualEdgeBase.EffectFollowsFromNature x y

theorem compositeConatusLaws : compositeConatus.ConatusBridges where
  b04DefinitionAffirms _ actual := actual
  b04AffirmationPrecludesInternalDestruction := by
    intro x c _ inside kill
    rcases inside with same | constituent
    · exact (Nat.ne_of_lt (occurrenceNextIncreasesRank x)) (congrArg occurrenceRank (same.symm.trans kill.2.2.2))
    · exact kill.2.1 constituent.1
  b05CooccurringDestroyerWouldDestroyFromWithin := by
    intro x y b kill co
    have eq : y = x := co.2.trans co.1.symm
    exact ((Nat.ne_of_lt (occurrenceNextIncreasesRank y)) (congrArg occurrenceRank (eq.trans kill.2.2.2))).elim
  b06RepelsWhatWouldDestroy := by
    intro x c _ kill _ _
    have differentEight := kill.2.2.1
    have nextEq := kill.2.2.2
    exact ⟨nextEq.symm ▸ (by
      rw [occurrenceNext,if_neg differentEight]
      exact chainNextIncreases x),nextEq⟩
  b06PowerInOppositionManifestsPersistence := by
    intro g a x hg attr expresses same opposing
    exact ⟨expresses.1,EthicaPartI.Extended.I36 featureExtendedI x trivial⟩
  b07ActualEssenceIdentifiesEffectsOfThisNature _ _ _ := Iff.rfl
  b07PowerWithThisDeterminateNatureHasSameEffect _ _ _ effort _ :=
    ⟨fun e => ⟨effort.1,e⟩,And.right⟩

def compositePersistenceLaws : EthicaPartIII.PersistenceBridges compositeConatus where
  intrinsicTerminationAt _ _ := False
  destructionByTime c x t := compositeConatus.destroys c x ∧ t = true
  b08FixedIntrinsicEndRequiresInternalDestroyer _ _ _ impossible := impossible.elim
  b08AbsentLaterNeedsDestruction := by
    intro w t v x _ _ _ absent
    have late : v = true := by
      cases v
      · exact (absent (.inl (.inr rfl))).elim
      · rfl
    have hx : (3 : Nat) ≤ x := Nat.le_of_not_gt (fun small => absent (.inl (.inl small)))
    have n4 : x ≠ (4 : Nat) := fun e => absent (.inr (.inl e))
    have n8 : x ≠ (8 : Nat) := fun e => absent (.inr (.inr e))
    have kill : compositeConatus.destroys (occurrenceNext x) x := ⟨hx,n4,n8,rfl⟩
    exact ⟨occurrenceNext x,kill,kill,late⟩

def compositeThroughIIIPersistence : EthicaClosed.ThroughIIIPersistence where
  toThroughII := compositeC.toThroughII
  affect := compositeAffect
  conatus := compositeConatus
  conatusLaws := compositeConatusLaws
  duration := compositePersistenceLaws

/-- III.4–8 now hold at the registered interface for the same
particulars as II.17: the trace's bearer outlasts its stimulus.
An identified outside terminating factor does not imply that
the stimulus had a time limit fixed by its own nature. -/
theorem compositeActualIII04ToIII08PersistentBodyAndTerminatedStimulus :
    compositeConatus.tendsToPersist (4 : Nat) ∧
    compositeConatus.SameOperativeProfile (4 : Nat) ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (4 : Nat) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (120 : Nat) ∧
    compositeConatus.destroys (124 : Nat) (120 : Nat) ∧
    ¬ compositeConatus.remainsWithin (124 : Nat) (120 : Nat) ∧
    compositeConatus.Contraries (124 : Nat) (120 : Nat) ∧
    ∀ t, ¬ compositePersistenceLaws.intrinsicTerminationAt (120 : Nat) t := by
  let F := compositeThroughIIIPersistence
  have kill : compositeConatus.destroys (124 : Nat) (120 : Nat) :=
    ⟨by decide,(by decide : (120 : Nat) ≠ 4),(by decide : (120 : Nat) ≠ 8),rfl⟩
  exact ⟨F.III06 (4 : Nat) (taggedFinite 4 (by decide)),
    (F.III07 (4 : Nat) (taggedFinite 4 (by decide))).1,.inr (.inl rfl),
    compositeActualDelayedTraceAndAssociation.2.1,kill,F.III04 (120 : Nat) (124 : Nat) trivial kill,
    F.III05 (124 : Nat) (120 : Nat) kill,(F.III08 (120 : Nat) (taggedFinite 120 (by decide))).1⟩

/-- Explanatory routes are indexed by the input, not by whether
the output was retroactively classified as an action. The two
defective mark slots are fixed by the Part II model. -/
def compositeFragmentaryInput (i : IdeaCoordinate) : Prop :=
  i = Sum.inl 3 ∨ i = Sum.inl 8

theorem compositeAdequacyIffNotFragmentary (i : IdeaCoordinate) :
    featureConceptualEdgeEpisode.AdequateIdea i ↔ ¬ compositeFragmentaryInput i := by
  constructor
  · intro adequate bad
    have mark := adequate (Sum.inr 99) trivial
    exact mark.elim (fun both => bad.elim both.1 both.2) (fun no => no rfl)
  · intro intact _ _
    exact .inl ⟨fun e => intact (.inl e),fun e => intact (.inr e)⟩

def compositeScopedAgency : EthicaClosed.ScopedAgencyLaws compositeAffect where
  mentalRealization h i f e := h = (3 : Nat) ∧
    featureConceptualEdgeBase.EffectFollowsFromNature (featureConceptualEdgeEpisode.ideaMode i) f ∧
    ((¬ compositeFragmentaryInput i ∧ e = (106 : Nat)) ∨
      (compositeFragmentaryInput i ∧ e = (5 : Nat)))
  adequateScope _ i := ¬ compositeFragmentaryInput i
  widenedScope _ i := compositeFragmentaryInput i
  perceptIsActual _ _ _ := trivial
  realizeFormalEffect := by
    intro h i f qua formal
    have who : h = (3 : Nat) := qua.elim And.right And.right
    classical
    by_cases bad : compositeFragmentaryInput i
    · exact ⟨(5 : Nat),who,formal,.inr ⟨bad,rfl⟩⟩
    · exact ⟨(106 : Nat),who,formal,.inl ⟨bad,rfl⟩⟩
  sufficientScope _ i _ adequate := (compositeAdequacyIffNotFragmentary i).mp adequate
  insufficientScope := by
    intro h i qua bad
    exact Classical.byContradiction (fun intact => bad ((compositeAdequacyIffNotFragmentary i).mpr intact))
  adequateRealization := by
    intro h i f e realized intact
    have who := realized.1
    have target := (realized.2.2.resolve_right (fun p => intact p.1)).2
    subst h; subst e
    exact compositeActualII40AndIII01Scope.2.1
  partialRealization := by
    intro h i f e realized bad
    have who := realized.1
    have target := (realized.2.2.resolve_left (fun p => p.1 bad)).2
    subst h; subst e
    exact compositeActualII40AndIII01Scope.2.2.1

def compositeThroughIIIAgency : EthicaClosed.ThroughIIIAgency where
  toThroughIIIPersistence := compositeThroughIIIPersistence
  agency := compositeScopedAgency
  individuals := compositeC.humanOrigin
  constitution := compositeC.constitution
  mentalPart := compositeC.partInIntellect

private theorem compositeCommonInputRealizesAction :
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) := by
  have edge := compositeActualII40AndIII01Scope.2.2.2.1
  exact ⟨(105 : Nat),edge,rfl,edge,.inl ⟨(compositeAdequacyIffNotFragmentary _).mp compositeCommonSeedAdequate,rfl⟩⟩

private theorem compositeFragmentaryInputRealizesPassion :
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 8) (5 : Nat) := by
  have edge : featureConceptualEdgeBase.EffectFollowsFromNature
      (featureConceptualEdgeEpisode.ideaMode (Sum.inl 8)) (223 : Nat) :=
    .inr ⟨rfl,.inr ⟨by decide,rfl⟩⟩
  exact ⟨(223 : Nat),edge,rfl,edge,.inr ⟨.inr rfl,rfl⟩⟩

def compositeProximateOrigin : EthicaClosed.ThroughIIIAgency.ScopedProximateOriginLaws
    compositeThroughIIIAgency compositeParts compositeIdeaParts where
  proximateMentalEffect h e := h = (3 : Nat) ∧ (e = (106 : Nat) ∨ e = (5 : Nat))
  locatesOrigin := by
    intro h b j e primary tag parts located
    have who := located.1
    subst h
    rcases located.2 with does | suffers
    · subst e
      exact ⟨Sum.inr 4,compositeActualII45ToII47DivineAspect.2.2.2.1,compositeCommonInputRealizesAction⟩
    · subst e
      exact ⟨Sum.inl 8,compositeActualII22ProperReflection.1,compositeFragmentaryInputRealizesPassion⟩

theorem compositeActualIII01III03ScopedOrigins :
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    compositeAffect.Suffers (3 : Nat) (5 : Nat) ∧
    (∃ i, featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧
      compositeScopedAgency.causedThroughIdea (3 : Nat) i (106 : Nat) ∧
      featureConceptualEdgeEpisode.AdequateIdea i) ∧
    (∃ i, featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧
      compositeScopedAgency.causedThroughIdea (3 : Nat) i (5 : Nat) ∧
      ¬ featureConceptualEdgeEpisode.AdequateIdea i) := by
  let F := compositeThroughIIIAgency
  have seen := compositeActualII45ToII47DivineAspect.2.2.2.1
  have active := ((F.III01 (3 : Nat) (Sum.inr 4) rfl trivial seen).2 (106 : Nat)
    compositeCommonInputRealizesAction).1 compositeCommonSeedAdequate
  have incomplete : ¬ featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 8) :=
    fun a => (compositeAdequacyIffNotFragmentary _).mp a (.inr rfl)
  have passive := ((F.III01 (3 : Nat) (Sum.inl 8) rfl trivial compositeActualII22ProperReflection.1).2
    (5 : Nat) compositeFragmentaryInputRealizesPassion).2 incomplete
  have locate := F.III03 compositeC.finiteIdeas compositeC.occurrences compositeC.bodilyComposition
    featureJointThroughII13.containment compositeMotion compositeParts compositeBodyPostulates
    compositeIdeaParts compositeProximateOrigin (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  exact ⟨active,passive,(locate (106 : Nat) ⟨rfl,.inl rfl⟩).1 active,
    (locate (5 : Nat) ⟨rfl,.inr rfl⟩).2 passive⟩

/-- Actual causal predicates remain nonempty and include the new
bodily operation edges. The original cross-attribute transfer
test is discharged separately for old and new edges. -/
def compositeAttributeDetermination : EthicaPartIII.AttrDeterminationBridges featureConceptualEdgeEpisode where
  bodyDeterminesThinking b i := featureConceptualEdgeBase.causes b (.existence (featureConceptualEdgeEpisode.ideaMode i))
  thinkingDeterminesBody i b o := featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode i) (.operation b o)
  b02AttributesDistinct := featureAttributeDetermination.b02AttributesDistinct
  b02CrossEffectWouldUseBodyAttribute g d a i hg body ga ext da edge :=
    featureAttributeDetermination.b02CrossEffectWouldUseBodyAttribute g d a i hg body ga ext da
      (compositeFormalExistenceOnly d i edge)
  b02ReverseEffectWouldUseThoughtAttribute := by
    intro g d a i o hg ht origin edge
    rcases edge with old | added
    · exact featureAttributeDetermination.b02ReverseEffectWouldUseThoughtAttribute g d a i o hg ht origin old
    · have assigned := (occurrenceIdeaHasThoughtAttribute i).2
      rcases added.2.2 with eq | eq
      · exact ((by decide : (2 : Nat) ≠ 1) (assigned.trans (congrArg occurrenceAttribute eq))).elim
      · exact ((by decide : (2 : Nat) ≠ 1) (assigned.trans (congrArg occurrenceAttribute eq))).elim

theorem compositeActualIII02NoCrossDetermination :
    featureConceptualEdgeBase.causes (120 : Nat) (.operation (4 : Nat) true) ∧
    featureConceptualEdgeBase.causes (223 : Nat) (.existence (219 : Nat)) ∧
    ¬ compositeAttributeDetermination.bodyDeterminesThinking (4 : Nat) (Sum.inl 8) ∧
    ¬ compositeAttributeDetermination.thinkingDeterminesBody (Sum.inl 8) (4 : Nat) true :=
  ⟨.inr ⟨rfl,rfl,.inr rfl⟩,.inl featureParallelEdgesRemainActual.2.2.1,
    EthicaPartIII.Extended.III02 featureExtendedI compositeC.toThroughII.II
      compositeAttributeDetermination (4 : Nat) (Sum.inl 8) true featureOwnBody trivial trivial⟩

def compositeEmbodied : EthicaClosed.ThroughIIIEmbodied where
  toThroughIIConstitution := compositeC
  affect := compositeAffect
  conatus := compositeConatus
  conatusLaws := compositeConatusLaws
  duration := compositePersistenceLaws

def compositeAwareness : EthicaPartIII.AwarenessBridges compositeConatus where
  awareOfPersistence h := compositeConatus.SameOperativeProfile h ∧
    ∀ b, featureConceptualEdgeEpisode.directMindObject h b → ∃ o i,
      featureConceptualEdgeEpisode.objectOccurrence b o ∧
      featureConceptualEdgeEpisode.occurrenceRepresentedBy i b o ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i
  tendsQuaIdea h i := featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
    compositeConatus.SameOperativeProfile h
  b09EssenceProfilePersistsInBothKinds _ _ seen profile :=
    ⟨fun _ => ⟨seen,profile⟩,fun _ => ⟨seen,profile⟩⟩
  b09SelfAwarenessTransfersToEffort _ profile evidence := ⟨profile,evidence⟩

theorem compositeActualIII09EffortAcrossIdeaKinds :
    compositeAwareness.awareOfPersistence (3 : Nat) ∧
    compositeAwareness.tendsQuaIdea (3 : Nat) (Sum.inl 8) ∧
    compositeAwareness.tendsQuaIdea (3 : Nat) (Sum.inr 4) := by
  obtain ⟨both,_,awareness⟩ := compositeEmbodied.III09 compositeAffectionLayer compositeReflection
    compositeMeta compositeSelfKnowledge compositeAwareness (3 : Nat) (0 : Nat) (4 : Nat)
    (120 : Nat) true rfl (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩
    ⟨rfl,.inr ⟨rfl,rfl⟩⟩ rfl
  exact ⟨awareness,(both (Sum.inl 8) compositeActualII22ProperReflection.1).2
    featureProjectionFromThisAffection.1,(both (Sum.inr 4)
    compositeActualII45ToII47DivineAspect.2.2.2.1).1 compositeCommonSeedAdequate⟩

/-- The current III.10 interface demands cooccurrence with the
own body for every perceived existence-target; it does not
guard that field by exclusion of the body's existence. -/
theorem compositeIII10UnrestrictedCooccurrenceImpossible :
    ¬ Nonempty (EthicaPartIII.BodilyExclusionBridges compositeConatus) := by
  rintro ⟨U⟩
  obtain ⟨b,eq8,eq4⟩ := U.b10ScopedPerceptionWouldRequireCooccurrence (3 : Nat) (4 : Nat)
    (Sum.inl 8) (8 : Nat) ⟨rfl,rfl⟩ compositeActualII22ProperReflection.1 rfl
  exact (by decide : (8 : Nat) ≠ 4) (eq8.trans eq4.symm)

/-- The actual bodily occurrence has a genuine operating cause,
but is not a cause of the original body's existence. This blocks
using the existence-only III.11 wrapper on this percept. -/
theorem compositeIII11OccurrenceIsNotOwnBodyExistenceCause :
    featureConceptualEdgeBase.causes (120 : Nat) (.operation (4 : Nat) true) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 8) = .existence (8 : Nat) ∧
    ¬ featureConceptualEdgeBase.causes (8 : Nat) (.existence (4 : Nat)) := by
  refine ⟨compositeActualIII02NoCrossDetermination.1,rfl,?_⟩
  rintro (prior | added)
  · rcases (featureExistenceCauseIff 8 4).mp prior with impossible | finite
    · exact (by decide : (8 : Nat) ≠ 0) impossible
    · exact (by decide : (8 : Nat) ≠ 108) finite.2
  · rcases added.2 with e | e
    · exact (by decide : (8 : Nat) ≠ 112) e
    · exact (by decide : (8 : Nat) ≠ 116) e

def compositeExperienced (h x : Nat) (t : Bool) : Prop :=
  h = 3 ∧ (x = 50 ∨
    ((x = 51 ∧ (t = false ∨ compositeImagination.remembersAt h (108 : Nat) t)) ∨
      (x = 52 ∧ t = true)))

def compositeCue (e x : Nat) : Prop :=
  (e = 120 ∧ (x = 50 ∨ x = 53)) ∨
  (e = 108 ∧ (x = 51 ∨ x = 53))

def compositeEfficientAffectSource (e x : Nat) : Prop :=
  (e = 120 ∧ x = 50) ∨ (e = 108 ∧ x = 52)

def compositeElicited (h e y : Nat) (t : Bool) : Prop :=
  (e = 120 ∨ e = 108) ∧ y = 51 ∧ compositeExperienced h y t

def compositeAffectiveRecall : EthicaPartIII.AffectiveRecall compositeImagination where
  experienced := compositeExperienced
  cue := compositeCue
  efficientSource := compositeEfficientAffectSource
  attributesExternally h e y t := compositeElicited h e y t ∨
    (compositeEfficientAffectSource e y ∧ compositeExperienced h y t)
  appetitive h e t := e = (120 : Nat) ∧ compositeExperienced h (51 : Nat) t
  appetiteAware h e t := e = (120 : Nat) ∧ compositeAwareness.awareOfPersistence h
  b14RecallOfCueReinstatesAffect := by
    intro h b e d x y u t o p ordered left right ex dy priorX priorY currentX recall
    refine ⟨priorY.1,?_⟩
    rcases priorY.2 with sustained | restored
    · exact .inl sustained
    · rcases restored with restored | fresh
      · have d108 : d = (108 : Nat) := recall.1
        subst d
        exact .inr (.inl ⟨restored.1,.inr recall⟩)
      · rcases dy with cue120 | cue108
        · rcases cue120.2 with q | q <;> omega
        · rcases cue108.2 with q | q <;> omega

def compositeSignedContribution (y : Nat) : Int :=
  if y = 51 then 1 else if y = 52 then -1 else 0

def compositeContribution (_h y : Nat) (_t : Bool) : EthicaClosed.ThroughIIIEmbodied.Direction :=
  if 0 < compositeSignedContribution y then .joy
  else if compositeSignedContribution y < 0 then .sadness else .neutral

def compositeAttribution :
    EthicaClosed.ThroughIIIEmbodied.AffectAttribution compositeEmbodied compositeAffectionLayer compositeAffectiveRecall where
  contribution := compositeContribution
  elicited := compositeElicited
  equalForce h good bad t :=
    compositeSignedContribution good = -compositeSignedContribution bad ∧
      compositeExperienced h good t ∧ compositeExperienced h bad t
  b15Accidental := by
    intro h b e d x y u t o p previousCue previousTarget clue yCue recall source neutral current ySeen indirect
    have owner : e = (120 : Nat) := by
      rcases source with first | other
      · exact first.1
      · simp [compositeContribution,compositeSignedContribution,other.2] at neutral
    refine ⟨.inl owner,?_,ySeen⟩
    rcases ySeen.2 with fixed | learned | fresh
    · exact (indirect (.inl ⟨owner,fixed⟩)).elim
    · exact learned.1
    · rcases yCue with left | right
      · rcases left.2 with q | q <;> omega
      · rcases right.2 with q | q <;> omega
  b15IdeaAccompanies _ _ _ _ elicited := .inl elicited
  b16FeatureActivation := by
    intro h e z f y t learned clue target img
    exact ⟨learned.2.2,⟨target.elim (fun x => .inl x.1) (fun x => .inr x.1),learned.2⟩⟩
  b17DirectCauseAppearsAsSuch _ _ _ _ _ exp cause := .inr ⟨cause,exp⟩

/-- The delayed neutral cue revives an affect otherwise absent at
the later time. The attribution attached to the cue does not turn
the cue into an efficient cause of the revived joy. -/
theorem compositeActualIII14III15RecalledJoy :
    compositeAffectiveRecall.experienced (3 : Nat) (51 : Nat) true ∧
    compositeAttribution.elicited (3 : Nat) (120 : Nat) (51 : Nat) true ∧
    ¬ compositeAffectiveRecall.efficientSource (120 : Nat) (51 : Nat) := by
  have le : compositeImagination.affectAt (4 : Nat) (120 : Nat) true false :=
    ⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩
  have ri : compositeImagination.affectAt (4 : Nat) (108 : Nat) false false :=
    ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩
  exact compositeEmbodied.III15 compositeAffectionLayer compositeAffectiveRecall compositeAttribution compositeAssociation
    (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) (108 : Nat) (50 : Nat) (51 : Nat)
    false true true false rfl trivial (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩
    (compositeBodyAt 108 (by decide) rfl) (by change (108 : Nat) ≠ 120; decide) (.inl rfl) le ri
    (.inl ⟨rfl,.inl rfl⟩) (.inr ⟨rfl,.inl rfl⟩)
    ⟨rfl,.inl rfl⟩ ⟨rfl,.inr (.inl ⟨rfl,.inl rfl⟩)⟩ ⟨rfl,.inl rfl⟩
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (fun no => no) (.inl ⟨rfl,rfl⟩) rfl
    (fun origin => origin.elim (fun h => (by decide : (51 : Nat) ≠ 50) h.2)
      (fun h => (by decide : (120 : Nat) ≠ 108) h.1))

theorem compositeActualRecalled108IsAnImage :
    ImaginesAt compositeParts compositeImagination (3 : Nat) (108 : Nat) true := by
  let b : Nat := 4
  have joint : compositeMotion.jointlyDeterminesEffect b (108 : Nat) false := ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  have live : featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true b := .inr (.inl rfl)
  have aff : compositeImagination.affectAt b (108 : Nat) false true :=
    ⟨joint,live,.inr (.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)⟩
  have seen := compositeActualII22ProperReflection.1
  have nature := compositeTwoDistinctExternalContributorsSamePercept.1
  exact ⟨Sum.inl 8,seen,⟨b,false,⟨rfl,rfl⟩,joint,live,⟨rfl,rfl⟩,seen,nature⟩⟩

theorem compositeActualIII16SharedFeatureIsNotCause :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .joy ∧
    ¬ compositeAffectiveRecall.efficientSource (53 : Nat) (51 : Nat) :=
  compositeEmbodied.III16 compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    (3 : Nat) (120 : Nat) (108 : Nat) (53 : Nat) (51 : Nat) true .joy
    compositeActualIII14III15RecalledJoy.2.1 (.inl ⟨rfl,.inr rfl⟩) (.inr ⟨rfl,.inr rfl⟩)
    compositeActualRecalled108IsAnImage rfl
    (fun e => e.elim (fun h => (by decide : (53 : Nat) ≠ 120) h.1)
      (fun h => (by decide : (53 : Nat) ≠ 108) h.1))

/-- Third Part 17: one actual image is the target of two
opposed orientations. The new sadness is not recollected through the
neutral cue; a paired historical trace is required by III.15. Equal
force belongs to this selected episode, not to every such opposition. -/
theorem compositeActualIII17SameObjectOpposedOrientations :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .sadness ∧
    (51 : Nat) ≠ 52 ∧ compositeAttribution.equalForce (3 : Nat) (51 : Nat) (52 : Nat) true ∧
    ¬ compositeAttribution.elicited (3 : Nat) (120 : Nat) (52 : Nat) true := by
  have grief : compositeExperienced 3 52 true := ⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨love,hate,distinct,equal⟩ := compositeEmbodied.III17 compositeAffectionLayer
    compositeAffectiveRecall compositeAttribution (3 : Nat) (120 : Nat) (108 : Nat)
    (53 : Nat) (51 : Nat) (52 : Nat) true compositeActualIII14III15RecalledJoy.2.1
    (.inl ⟨rfl,.inr rfl⟩) (.inr ⟨rfl,.inr rfl⟩) compositeActualRecalled108IsAnImage rfl
    compositeActualIII16SharedFeatureIsNotCause.2 ⟨grief,rfl⟩ (.inr ⟨rfl,rfl⟩)
    ⟨by decide,compositeActualIII14III15RecalledJoy.1,grief⟩
  exact ⟨love,hate,distinct,equal,fun bad => (by decide : (52 : Nat) ≠ 51) bad.2.1⟩

theorem compositeIII15MereCooccurrenceDoesNotTransfer :
    ¬ (∀ h e x y t, compositeAffectiveRecall.cue e x →
      compositeAffectiveRecall.efficientSource e x →
      compositeAttribution.contribution h x t = .neutral →
      compositeAffectiveRecall.experienced h x t →
      compositeAffectiveRecall.experienced h y t →
      ¬ compositeAffectiveRecall.efficientSource e y →
      compositeAttribution.elicited h e y t) := by
  intro transfer
  exact compositeActualIII17SameObjectOpposedOrientations.2.2.2.2
    (transfer (3 : Nat) (120 : Nat) (50 : Nat) (52 : Nat) true
      (.inl ⟨rfl,.inl rfl⟩) (.inl ⟨rfl,rfl⟩) rfl ⟨rfl,.inl rfl⟩
      ⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩
      (fun s => s.elim (fun n => (by decide : (52 : Nat) ≠ 50) n.2)
        (fun n => (by decide : (120 : Nat) ≠ 108) n.1)))

/-- The ordinary ideatum projection of this model has no
operation-tagged idea at all. II.7's tagged theorem cannot be
instantiated at an operation by reusing a body's primary idea. -/
theorem compositeII07OperationHasNoOrdinaryIdeaTag (b : Nat) (o : Bool) :
    ¬ ∃ i, featureConceptualEdgeBase.ideatum i = .operation b o := by
  rintro ⟨i,tag⟩
  rcases i with x | x <;> exact EthicaTarget.noConfusion tag

/-- Operation-resolved image: the witnessed act is attached, not
recovered from the abstract idea alone. Cognitive content and
bodily activation remain separate but aligned in this episode. -/
structure CompositeOperationImage (h b e : Nat) (o t : Bool) : Type where
  i : IdeaCoordinate
  own : featureConceptualEdgeEpisode.directMindObject h b
  bodily : compositeImagination.affectAt b e o t
  represents : featureConceptualEdgeEpisode.occurrenceRepresentedBy i b o
  accessible : featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i
  presented : compositeImagination.presentsAsHere h e i t

def compositeOperation120 : CompositeOperationImage (3 : Nat) (4 : Nat) (120 : Nat) true true where
  i := Sum.inl 8
  own := ⟨rfl,rfl⟩
  bodily := ⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
  represents := ⟨rfl,rfl⟩
  accessible := compositeActualII22ProperReflection.1
  presented := compositeActualFalsePresence.1

def compositeOperation108 : CompositeOperationImage (3 : Nat) (4 : Nat) (108 : Nat) false true where
  i := Sum.inl 8
  own := ⟨rfl,rfl⟩
  bodily := ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inr (.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)⟩
  represents := ⟨rfl,rfl⟩
  accessible := compositeActualII22ProperReflection.1
  presented := ⟨(4 : Nat),false,⟨rfl,rfl⟩,⟨rfl,.inl ⟨rfl,rfl⟩⟩,.inr (.inl rfl),
    ⟨rfl,rfl⟩,compositeActualII22ProperReflection.1,compositeTwoDistinctExternalContributorsSamePercept.1⟩

/-- III.18: a date of reference selects the same bodily operation
within this episode. It need not fix the accompanying doubt. -/
structure CompositeDatedView {h b e : Nat} {o t : Bool}
    (_ : CompositeOperationImage h b e o t) where
  reference : EthicaPartIII.TimeReference
  isolatedOperation : Bool
  sameOperation : isolatedOperation = o
  unresolved : Prop

theorem compositeIII18SameOperationForIsolatedViews {h b e : Nat} {o t : Bool}
    (occ : CompositeOperationImage h b e o t)
    (v w : CompositeDatedView occ) (affectOf : Nat → Bool → Bool → Nat) :
    v.isolatedOperation = w.isolatedOperation ∧
    affectOf h v.isolatedOperation t = affectOf h w.isolatedOperation t := by
  have eq := v.sameOperation.trans w.sameOperation.symm
  exact ⟨eq,congrArg (fun x => affectOf h x t) eq⟩

theorem compositeActualIII18ImageStableAcrossDatesDespiteDoubt :
    ∃ v w : CompositeDatedView compositeOperation120,
      v.reference = .past ∧ w.reference = .future ∧
      v.isolatedOperation = w.isolatedOperation ∧ v.unresolved ∧ ¬ w.unresolved := by
  let v : CompositeDatedView compositeOperation120 := ⟨.past,true,rfl,True⟩
  let w : CompositeDatedView compositeOperation120 := ⟨.future,true,rfl,False⟩
  exact ⟨v,w,rfl,rfl,(compositeIII18SameOperationForIsolatedViews compositeOperation120 v w
    (fun _ op _ => if op then 51 else 50)).1,trivial,id⟩

/-- The unrestricted old isolation condition cannot hold for a
single date of this very image when the actual operation is not
kept as an argument: the idea also represents distinct operation
false. This is stronger than a bare difference of date labels. -/
theorem compositeIII18OldIsolationDisallowsActualDate
    (V : EthicaClosed.ThroughIIIEmbodied.TemporalImageCore compositeEmbodied compositeAffectionLayer)
    (r : EthicaPartIII.TimeReference) :
    ¬ (V.dated (3 : Nat) (Sum.inl 8) true r ∧ V.isolated (3 : Nat) (Sum.inl 8) true r) := by
  intro dates
  have a := V.b18IsolatedAspectTracksSameOccurrence (3 : Nat) (4 : Nat) (120 : Nat) true
    (Sum.inl 8) true r compositeOperation120.represents compositeOperation120.presented dates.1 dates.2
  have b := V.b18IsolatedAspectTracksSameOccurrence (3 : Nat) (4 : Nat) (108 : Nat) false
    (Sum.inl 8) true r compositeOperation108.represents compositeOperation108.presented dates.1 dates.2
  exact Bool.noConfusion (a.symm.trans b)

/-- Parallel comparison along an operation witness. This is a
scoped replacement for the existence-target route: A4 supplies
knowledge of the actual operation's cause; the shared two-time
capacity interpretation supplies direction, not II.7 alone. -/
theorem compositeActualIII11OperationDirection :
    featureConceptualEdgeBase.dependsForKnowledge (.operation (4 : Nat) true) (120 : Nat) ∧
    (compositeAffect.capacityAt (4 : Nat) false < compositeAffect.capacityAt (4 : Nat) true) ∧
    (compositeAffect.capacityAt (3 : Nat) false < compositeAffect.capacityAt (3 : Nat) true) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (120 : Nat) := by
  have dependency := (EthicaPartI.Core.A4 featureExtendedI.val (120 : Nat) (.operation (4 : Nat) true)
    compositeActualIII02NoCrossDetermination.1).1
  exact ⟨dependency,(by change 4 < (5 : Nat); decide),(by change 3 < (4 : Nat); decide),
    compositeActualDelayedTraceAndAssociation.2.1⟩

/-- Favorability is supplied by the direction of the experienced
affect attributed to this object, not by its actual presence.
The attraction below holds of this episode, not of every replay. -/
def compositeFavorableImageEffort (h b e : Nat) (o t : Bool) : Prop :=
  ∃ _occ : CompositeOperationImage h b e o t,
    compositeConatus.tendsToPersist h ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution h e t .joy

theorem compositeActualIII12AttractionToAbsentImage :
    compositeFavorableImageEffort (3 : Nat) (4 : Nat) (120 : Nat) true true ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (120 : Nat) := by
  have elicited := compositeActualIII14III15RecalledJoy.2.1
  have joyful := compositeEmbodied.III15c compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    (3 : Nat) (120 : Nat) (51 : Nat) true .joy ⟨compositeActualIII14III15RecalledJoy.1,rfl⟩ elicited
  exact ⟨⟨compositeOperation120,compositeThroughIIIPersistence.III06 (3 : Nat) (taggedFinite 3 (by decide)),joyful⟩,
    compositeActualIII11OperationDirection.2.2.2⟩

/-- The present imagination layer has no blocks. Consequently no
counterimage can both be imagined now and suppress the cue now.
This does not disallow a later version with actual exclusion. -/
theorem compositeIII13NoActualBlockingCounterimage :
    ¬ ∃ d, ImaginesAt compositeParts compositeImagination (3 : Nat) d true ∧
      (ImaginesAt compositeParts compositeImagination (3 : Nat) d true →
        compositeImagination.blocksPresence (3 : Nat) (120 : Nat) true) :=
  fun ⟨_,actual,blocks⟩ => blocks actual

def compositeConstitutionalContext : compositeThroughIIIAgency.ConstitutionalContext where
  finite := compositeC.finiteIdeas
  occurrence := compositeC.occurrences
  body := compositeC.bodilyComposition

/-- IV.1 positive content is the actual bodily effect 8, not the
assertion that the external stimulus 120 is still present. -/
def compositePositiveContent :
    EthicaClosed.PositiveContentLaws compositeThroughIIIAgency compositeTruth compositeJudgment where
  positiveIn p i := p = (8 : Nat) ∧ i = (Sum.inl 8 : IdeaCoordinate)
  erasedByTruthAsSuch h i p := featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true p
  divineScopeForPositiveContent _ _ _ _ pos := .inl pos.2
  erasureWouldBeInternalDestruction := by
    intro h i p pos truth erased
    have live : featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true p :=
      .inr (.inr pos.1)
    exact (erased.2 live).elim

theorem compositeActualIV01TrueIdeaPreservesPositiveContent :
    compositePositiveContent.positiveIn (8 : Nat) (Sum.inl 8) ∧
    ¬ compositePositiveContent.erasedByTruthAsSuch (3 : Nat) (Sum.inl 8) (8 : Nat) ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inl 8) ∧
    compositeJudgment.judgmentFalseIn (Sum.inl 8) (3 : Nat) ∧
    ¬ ContextualReading ⟨[Sum.inl 120],none⟩ .positive := by
  exact ⟨⟨rfl,rfl⟩,compositeThroughIIIAgency.IV01 compositeConstitutionalContext compositeTruth compositeJudgment
    compositeJudgmentBridges compositePositiveContent (3 : Nat) (Sum.inl 8) compositeActualFalsePresence (8 : Nat) ⟨rfl,rfl⟩,
    compositeActualII32ToII36TruthAndError.1,compositeActualFalsePresence,
    compositeII49ScholiumThreeContexts.2.2.2.1⟩

def compositeOwnPreservationUtility (h x : Nat) : Prop :=
  featureConceptualEdgeEpisode.directMindObject h x ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true x

/-- The concrete positive IV.8 instance evaluates the persistence
of the own body, not the actual presence of either external cue.
Negative evaluation and independent practical choice are not
realized by this layer. -/
def compositeEthicalVocabulary : EthicaPartIV.Vocabulary compositeAffect where
  usefulTo := compositeOwnPreservationUtility
  certainlyKnowsUseful h x := compositeOwnPreservationUtility h x ∧ compositeAwareness.awareOfPersistence h
  blocksHaving _ _ _ := False
  certainlyKnowsObstruction _ _ _ := False
  byEssenceEntailsExistence x := featureConceptualEdgeBase.ExistsNecessarily x
  byEssenceExcludesExistence x := ¬ featureConceptualEdgeBase.Exists x
  knowsCausesSettleProduction _ := False
  pullsToward h e o := compositeFavorableImageEffort h (4 : Nat) e o true
  incompatibleEnds o p := o ≠ p
  temporalAspect h e t r := ∃ v : CompositeDatedView compositeOperation120,
    h = (3 : Nat) ∧ e = (120 : Nat) ∧ t = true ∧ v.reference = r
  appetiteForEnd h o := ∃ e, compositeFavorableImageEffort h (4 : Nat) e o true
  explicableThroughOwnLaws := featureConceptualEdgeBase.EffectFollowsFromNature
  eligibleSingular := featureConceptualEdgeBase.FiniteDeterminate
  powerRank := occurrenceRank

def compositeConsciousEvaluation :
    EthicaClosed.ConsciousEvaluationLaws compositeThroughIIIAgency compositeEthicalVocabulary where
  concerns h e b _ := featureConceptualEdgeEpisode.directMindObject h b ∧ e = b
  raisesCapacity h b _ := compositeOwnPreservationUtility h b
  lowersCapacity _ _ _ := False
  joyAs h _ _ i := h = (3 : Nat) ∧ i = (Sum.inl 8 : IdeaCoordinate)
  sadnessAs _ _ _ _ := False
  consciouslyUptakes h i k := featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
    featureConceptualEdgeBase.ideatum k = .existence (featureConceptualEdgeEpisode.ideaMode i) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea h k
  warrantsUtilityAttribution h e _ := compositeOwnPreservationUtility h e ∧ compositeAwareness.awareOfPersistence h
  warrantsObstructionAttribution _ _ _ := False
  preservationAndCapacity := by
    intro h e b o linked _
    have eq := linked.2
    subst e
    exact ⟨Iff.rfl,⟨fun ⟨_,_,blocked⟩ => blocked,False.elim⟩⟩
  demonstratedAttribution _ _ _ _ _ :=
    ⟨Iff.rfl,⟨fun ⟨_,_,blocked,_⟩ => False.elim blocked,fun a => a.2.elim⟩⟩
  sameOccurrenceValence := by
    intro h b o i own rep
    exact ⟨⟨fun _ => ⟨own.1,rep.1⟩,fun _ => ⟨own,.inr (.inl own.2)⟩⟩,Iff.rfl⟩
  reflectiveUptakeAcrossSameOccurrence _ _ _ _ _ _ _ seen target reflected :=
    ⟨seen,target,reflected⟩

theorem compositeActualIV08ConsciousGoodDoesNotEndPassivity :
    compositeEthicalVocabulary.Good (3 : Nat) (4 : Nat) ∧
    compositeConsciousEvaluation.consciouslyUptakes (3 : Nat) (Sum.inl 8) (Sum.inl 219) ∧
    compositeAffect.Suffers (3 : Nat) (5 : Nat) := by
  obtain ⟨i,k,rep,tag,good,_⟩ := compositeThroughIIIAgency.IV08 compositeConstitutionalContext
    compositeEthicalVocabulary compositeConsciousEvaluation compositeReflection compositeMeta
    (3 : Nat) (0 : Nat) (4 : Nat) (4 : Nat) true rfl (taggedFinite 3 (by decide))
    (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩ rfl ⟨⟨rfl,rfl⟩,rfl⟩
  have ieq : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  subst i
  have keq : k = (Sum.inl 219 : IdeaCoordinate) := existenceTag k 219 tag
  subst k
  have helpful : compositeEthicalVocabulary.usefulTo (3 : Nat) (4 : Nat) := ⟨⟨rfl,rfl⟩,.inr (.inl rfl)⟩
  have actualGood : compositeEthicalVocabulary.Good (3 : Nat) (4 : Nat) :=
    ⟨helpful,helpful,compositeActualIII09EffortAcrossIdeaKinds.1⟩
  exact ⟨actualGood,(good.mp actualGood).2.1,compositeActualIII01III03ScopedOrigins.2.1⟩

/-- Two actual operations are represented by the very same idea.
Consequently an IV.8 law that keys sadness only by idea cannot
separate obstruction in operation 108 from operation 120. This
is independent of whether the obstruction is actually bad. -/
theorem compositeIV08IdeaOnlyValenceCannotSeparateOperations
    (B : EthicaClosed.ConsciousEvaluationLaws compositeThroughIIIAgency compositeEthicalVocabulary)
    (collapsed : B.sadnessAs (3 : Nat) (4 : Nat) false (Sum.inl 8) ↔
      B.sadnessAs (3 : Nat) (4 : Nat) true (Sum.inl 8)) :
    B.lowersCapacity (3 : Nat) (4 : Nat) false ↔ B.lowersCapacity (3 : Nat) (4 : Nat) true := by
  have for108 := (B.sameOccurrenceValence (3 : Nat) (4 : Nat) false (Sum.inl 8)
    compositeOperation108.own compositeOperation108.represents).2
  have for120 := (B.sameOccurrenceValence (3 : Nat) (4 : Nat) true (Sum.inl 8)
    compositeOperation120.own compositeOperation120.represents).2
  exact for108.trans (collapsed.trans for120.symm)

/-- A practical comparison on the same body has separate obstruction
and epistemic warrant. Neither is deduced from the sadness token. -/
def compositePracticalObstruction (h x y : Nat) : Prop := h = 3 ∧ x = 108 ∧ y = 4

def compositeScopedEthicalVocabulary (block warrant : Prop) : EthicaPartIV.Vocabulary compositeAffect :=
  { compositeEthicalVocabulary with
    blocksHaving := fun h x y => compositePracticalObstruction h x y ∧ block
    certainlyKnowsObstruction := fun h x y => compositePracticalObstruction h x y ∧ block ∧ warrant }

theorem compositeActualOwnBodyHelpful :
    compositeEthicalVocabulary.Good (3 : Nat) (4 : Nat) :=
  let help : compositeEthicalVocabulary.usefulTo (3 : Nat) (4 : Nat) := ⟨⟨rfl,rfl⟩,.inr (.inl rfl)⟩
  ⟨help,help,compositeActualIII09EffortAcrossIdeaKinds.1⟩

def compositeScopedConsciousEvaluation (block warrant : Prop) :
    EthicaClosed.ConsciousEvaluationLaws compositeThroughIIIAgency (compositeScopedEthicalVocabulary block warrant) where
  concerns h e b o := featureConceptualEdgeEpisode.directMindObject h b ∧
    ((o = true ∧ e = b) ∨ (o = false ∧ e = (108 : Nat)))
  raisesCapacity h b o := compositeOwnPreservationUtility h b ∧ o = true
  lowersCapacity h b o := featureConceptualEdgeEpisode.directMindObject h b ∧ o = false ∧ block
  joyAs h b o i := h = (3 : Nat) ∧ b = (4 : Nat) ∧ o = true ∧ i = (Sum.inl 8 : IdeaCoordinate)
  sadnessAs h b o i := h = (3 : Nat) ∧ b = (4 : Nat) ∧ o = false ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ block
  consciouslyUptakes := compositeConsciousEvaluation.consciouslyUptakes
  warrantsUtilityAttribution h e _ := compositeOwnPreservationUtility h e ∧ compositeAwareness.awareOfPersistence h
  warrantsObstructionAttribution _ _ _ := warrant
  preservationAndCapacity := by
    intro h e b o linked _
    have own := linked.1
    rcases own with ⟨rfl,rfl⟩
    rcases linked.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨⟨fun u => ⟨u,rfl⟩,And.left⟩,
        ⟨fun ⟨_,_,blocked⟩ => (by decide : (4 : Nat) ≠ 108) blocked.1.2.1 |>.elim,
          fun v => Bool.noConfusion v.2.1⟩⟩
    · exact ⟨⟨fun u => (by decide : (108 : Nat) ≠ 4) u.1.2 |>.elim,
          fun v => Bool.noConfusion v.2⟩,
        ⟨fun ⟨_,_,blocked⟩ => ⟨⟨rfl,rfl⟩,rfl,blocked.2⟩,
          fun v => ⟨(4 : Nat),compositeActualOwnBodyHelpful,⟨rfl,rfl,rfl⟩,v.2.2⟩⟩⟩
  demonstratedAttribution := by
    intro h e b o _
    refine ⟨Iff.rfl, ?_⟩
    exact ⟨fun ⟨y,g,blocked,knows⟩ => ⟨⟨y,g,blocked⟩,knows.2.2⟩,
      fun ⟨⟨y,g,blocked⟩,wit⟩ => ⟨y,g,blocked,blocked.1,blocked.2,wit⟩⟩
  sameOccurrenceValence := by
    intro h b o i own rep
    exact ⟨⟨fun p => ⟨own.1,own.2,p.2,rep.1⟩,fun p => ⟨⟨own,.inr (.inl own.2)⟩,p.2.2.1⟩⟩,
      ⟨fun p => ⟨own.1,own.2,p.2.1,rep.1,p.2.2⟩,fun p => ⟨own,p.2.2.1,p.2.2.2.2⟩⟩⟩
  reflectiveUptakeAcrossSameOccurrence _ _ _ _ _ _ _ seen target reflected :=
    ⟨seen,target,reflected⟩

theorem compositeActualIV08ScopedObstruction (block warrant : Prop) :
    let V := compositeScopedEthicalVocabulary block warrant
    let E := compositeScopedConsciousEvaluation block warrant
    V.Good (3 : Nat) (4 : Nat) ∧
    (V.Bad (3 : Nat) (108 : Nat) ↔ block ∧ warrant) ∧
    (E.sadnessAs (3 : Nat) (4 : Nat) false (Sum.inl 8) ↔ block) ∧
    ¬ E.sadnessAs (3 : Nat) (4 : Nat) true (Sum.inl 8) := by
  dsimp
  obtain ⟨i,k,rep,tag,_,bad⟩ := compositeThroughIIIAgency.IV08 compositeConstitutionalContext
    (compositeScopedEthicalVocabulary block warrant) (compositeScopedConsciousEvaluation block warrant)
    compositeReflection compositeMeta (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) false rfl
    (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool)) compositeOperation108.own rfl
    ⟨compositeOperation108.own,.inr ⟨rfl,rfl⟩⟩
  have ieq : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  subst i
  have keq : k = (Sum.inl 219 : IdeaCoordinate) := existenceTag k 219 tag
  subst k
  refine ⟨compositeActualOwnBodyHelpful, ?_, ?_, ?_⟩
  · constructor
    · intro v
      have got := bad.mp v
      exact ⟨got.1.2.2.2.2,got.2.2⟩
    · intro p
      exact bad.mpr ⟨⟨rfl,rfl,rfl,rfl,p.1⟩,
        compositeActualIV08ConsciousGoodDoesNotEndPassivity.2.1,p.2⟩
  · exact ⟨fun p => p.2.2.2.2,fun p => ⟨rfl,rfl,rfl,rfl,p⟩⟩
  · exact fun p => Bool.noConfusion p.2.2.1

/-- V.3: substituting the adequate concept while demanding the
numerical identity of the old passive effect is impossible in
the current III.1 realization model. Adequate recognition of a
common aspect is not itself a new explanatory cause of effect 5. -/
theorem compositeV03NoAdequateOriginOfOldPassiveEffect :
    ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (5 : Nat) := by
  intro presumed
  have active := ((compositeThroughIIIAgency.III01 (3 : Nat) (Sum.inr 4) rfl trivial
    compositeActualII45ToII47DivineAspect.2.2.2.1).2 (5 : Nat) presumed).1 compositeCommonSeedAdequate
  exact compositeAffect.actionAndPassionCannotBeSameEffectInSameScope _ _ active
    compositeActualIV08ConsciousGoodDoesNotEndPassivity.2.2

theorem compositeV03SameEffectTransferMustBeRestricted
    (U : EthicaClosed.ThroughIIIAgency.AdequateAffectUnderstanding compositeThroughIIIAgency) :
    U.confoundedConceptionOf (3 : Nat) (5 : Nat) (Sum.inl 8) →
    ¬ U.distinctConceptionOfSameMentalAspect (3 : Nat) (5 : Nat) (Sum.inl 8) (Sum.inr 4) :=
  fun confused same => compositeV03NoAdequateOriginOfOldPassiveEffect
    (U.convertsOperativeExplanation _ _ _ _ confused compositeFragmentaryInputRealizesPassion same
      compositeCommonSeedAdequate)

def compositeDependenceAtEffect :
    EthicaClosed.DependenceAtEffect compositeThroughIIIAgency where
  naturalPart h := featureConceptualEdgeBase.InGod (0 : Nat) h
  cannotBeConceivedAloneAt h e := compositeAffect.causallyContributes h e ∧
    ¬ compositeAffect.clearFromCauseAlone h e
  partialNaturalCause := by
    intro h e human contribution incomplete
    have eq : h = (3 : Nat) := human
    subst h
    exact ⟨.inr ⟨by decide,rfl⟩,contribution,incomplete⟩

def compositeExternalPower :
    EthicaClosed.QualitativeExternalPower compositeThroughIIIAgency compositeEthicalVocabulary where
  stronger x y := occurrenceRank x < occurrenceRank y
  canDestroy y x := occurrenceRank x < occurrenceRank y ∧ occurrenceAttribute x = occurrenceAttribute y
  noSelfComparison _ := Nat.lt_irrefl _
  extendStronger _ _ _ := Nat.lt_trans
  strongerDestroyer := by
    intro x finite
    have low : (3 : Nat) ≤ x := finite.2.1
    have nextFinite : (3 : Nat) ≤ occurrenceNext x := by
      by_cases eq : x = (8 : Nat)
      · subst x; decide
      · rw [occurrenceNext,if_neg eq]
        exact Nat.le_trans low (Nat.le_of_lt (chainNextIncreases x))
    exact ⟨occurrenceNext x,taggedFinite _ nextFinite,
      occurrenceNextIncreasesRank x,occurrenceNextIncreasesRank x,(occurrenceNextPreservesAttribute low).symm⟩

/-- A checked IV.4 route at the very mind whose passive effect
was carried into IV.8. Here actual external termination already
rules out sole self-explanation; no stronger-power possibility
is illicitly upgraded to an actual destroying event. -/
theorem compositeActualIV04FiniteMindIsExposed :
    compositeDependenceAtEffect.naturalPart (3 : Nat) ∧
    compositeDependenceAtEffect.cannotBeConceivedAloneAt (3 : Nat) (5 : Nat) ∧
    featureConceptualEdgeBase.ultimateConserves (0 : Nat) (3 : Nat) ∧
    (∃ c, compositeExternalPower.stronger (3 : Nat) c ∧
      compositeExternalPower.canDestroy c (3 : Nat)) ∧
    ¬ (∀ c, compositeConatus.destroys c (3 : Nat) → compositeConatus.remainsWithin c (3 : Nat)) := by
  let F := compositeThroughIIIAgency
  have finite := taggedFinite 3 (by decide)
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have produced : featureConceptualEdgeBase.produces (0 : Nat) (3 : Nat) := ⟨rfl,(by decide : (3 : Nat) ≠ 0)⟩
  have conserve := (EthicaPartI.Extended.I24c featureExtendedI (0 : Nat) (3 : Nat) hg
    (by change (3 : Nat) ≠ 0; decide) finite.1 produced).2.2.1
  have dep := F.IV02 compositeDependenceAtEffect (3 : Nat) (5 : Nat) rfl
    compositeActualIV08ConsciousGoodDoesNotEndPassivity.2.2
  obtain ⟨c,_,_,strong,canKill⟩ := (F.IV03 compositeEthicalVocabulary compositeExternalPower (3 : Nat) finite).1
  have kills : compositeConatus.destroys (7 : Nat) (3 : Nat) :=
    ⟨by decide,(by decide : (3 : Nat) ≠ 4),(by decide : (3 : Nat) ≠ 8),rfl⟩
  exact ⟨dep.2.1,dep.2.2,conserve,⟨c,strong,canKill⟩,
    fun onlyOwn => F.layer.III04 (3 : Nat) (7 : Nat) finite.1 kills (onlyOwn (7 : Nat) kills)⟩

/-- IV.20–24 are added on the existing persistence carrier.
Rank is an ordinal modeling choice, not a quantitative claim
about Spinoza's power. Explanatory priority is kept outside the
persistent profile, not read from an object's numeric label. -/
def compositePractical : EthicaPartIV.PracticalEssence compositeEthicalVocabulary compositeConatus where
  judgedGood := compositeEthicalVocabulary.Good
  judgedBad := compositeEthicalVocabulary.Bad
  seeksByOwnLaws h x t := compositeEthicalVocabulary.Good h x ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase t x
  avoidsByOwnLaws h x _ := compositeEthicalVocabulary.Bad h x
  desiresLivingWell h := featureConceptualEdgeEpisode.human h ∧
    ∃ e, compositeAffect.Acts h e
  desiresActualLife h := featureConceptualEdgeEpisode.human h ∧
    ∃ e, compositeConatus.effectOfPersistence h e
  priorInConception h e p := e ≠ p ∧ ¬ compositeConatus.effectOfPersistence h p
  properUtilityBasis h e := compositeEthicalVocabulary.VirtuousPower h e ∧
    ∃ p, compositeConatus.effectOfPersistence h p
  reasonDirects h e := featureConceptualEdgeEpisode.human h ∧ compositeAffect.Acts h e
  livedThroughOwnPower := compositeAffect.Acts
  preservesThroughOwnPower := compositeConatus.effectOfPersistence
  preservativeCapacity := occurrenceRank
  virtueDegree := occurrenceRank
  neglectsPreservation h := ¬ compositeConatus.tendsToPersist h
  impotentInPreservation h := ¬ compositeConatus.tendsToPersist h

theorem compositePracticalLaws :
    EthicaPartIV.PracticalBridges compositeEthicalVocabulary compositeConatus compositePractical where
  b20VirtueOrderPreservesCapacityOrder _ _ w := w
  b20NeglectShowsImpotence _ w := w
  b21DesiringWellExpressesActualEssence _ w := ⟨w.2.choose,w.2.choose_spec.1⟩
  b21SameEndInPersistentEffort _ e desired persists := ⟨desired.1,e,persists⟩
  b22EssenceCannotPrecedeItself _ _ h := h.1 rfl
  b22VirtueUsesThisEssence _ _ virtue := virtue.2.1
  b22PriorityWouldTransferToSameEssence _ _ _ _ persistent priority := (priority.2 persistent).elim
  b22cVirtueIsAnInstanceOfLivingWell _ e virtue := ⟨virtue.1,e,virtue.2.1,.inl virtue.2.1,virtue.2.1⟩
  b22cLivingDesireSuppliesUtilityBasis _ _ virtue desire := ⟨virtue,desire.2⟩
  b23PartialEffectNotThroughOwnLaws _ _ passive := passive.2.2
  b23AdequateAgencySatisfiesOwnLaws _ _ active := ⟨active.1,active.1⟩
  b24VirtueGivesAgency _ _ virtue := ⟨virtue.2.1,.inl virtue.2.1,virtue.2.1⟩
  b24AdequateProximateOriginIsRational _ _ virtue actual := ⟨virtue.1,actual⟩
  b24ThisAgencyCountsAsLivingAndPreservation h _ virtue := by
    have who : h = (3 : Nat) := virtue.1
    have nonzero : h ≠ (0 : Nat) := fun eq => (by decide : (3 : Nat) ≠ 0) (who.symm.trans eq)
    exact ⟨⟨virtue.2.1,.inl virtue.2.1,virtue.2.1⟩,nonzero,virtue.2.1⟩
  b24RationalOriginSufficesForThisEffect _ _ w := w.2

def compositeVirtue : EthicaClosed.ThroughIVVirtue where
  toThroughIIIPersistence := compositeThroughIIIPersistence
  evaluation := compositeEthicalVocabulary
  practical := compositePractical
  practicalLaws := compositePracticalLaws

theorem compositeActualIV22cReasonedActionHasUtilityBasis :
    compositeEthicalVocabulary.VirtuousPower (3 : Nat) (106 : Nat) ∧
    compositePractical.properUtilityBasis (3 : Nat) (106 : Nat) := by
  have actual := compositeActualIII01III03ScopedOrigins.1
  have virtue : compositeEthicalVocabulary.VirtuousPower (3 : Nat) (106 : Nat) := ⟨rfl,actual.1,actual.1⟩
  have persists : compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) :=
    ⟨(by decide : (3 : Nat) ≠ 0),actual.1⟩
  exact ⟨virtue,(compositeVirtue.IV22c (3 : Nat) (106 : Nat) (106 : Nat)
    (taggedFinite 3 (by decide)) virtue persists).2⟩

def compositeEternalAspect : EthicaPartV.EternalAspect featureConceptualEdgeEpisode where
  necessityAspectOf i b := featureConceptualEdgeBase.ideatum i = .essence b
  eternallyConceived i := ∃ b, featureConceptualEdgeBase.ideatum i = .essence b
  contributesToMindEssence i h :=
    ∃ b, featureConceptualEdgeEpisode.directMindObject h b ∧ featureConceptualEdgeBase.ideatum i = .essence b
  mentallyLastsAt h t := ∃ b, featureConceptualEdgeEpisode.directMindObject h b ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase t b
  personalMemoryAt h t := ∃ d, compositeImagination.remembersAt h d t
  b22ProjectBodilyEssenceFromWhole := by
    intro g b whole hg _ _ _ _ _
    have ne := (occurrenceIdeaHasThoughtAttribute (Sum.inr b)).1
    exact ⟨Sum.inr b,rfl,.inr ⟨ne,hg.1.1⟩,rfl,⟨b,rfl⟩⟩
  b23SameDirectBodySuppliesEssentialAspect _ b _ direct tag _ := ⟨b,direct,tag⟩

def compositeEternal : EthicaClosed.ThroughVEternal where
  toThroughIVVirtue := compositeVirtue
  eternal := compositeEternalAspect
  eternalEssenceInPower _g _ _ hg _ _ _ _ := hg.1.1
  humanOrigin := compositeC.humanOrigin
  mindOrigin := compositeC.constitution
  mindPart := compositeC.partInIntellect
  finiteIdeas := compositeC.finiteIdeas
  occurrence := compositeC.occurrences
  mindBody := compositeC.bodilyComposition

/-- V.22 and V.23 now call the registered I.25 / II.3 / I.35 /
II.13 chain in the same actual body-and-mind model. The essence
idea is not the primary existence-tagged idea; its necessity is
not evaluated using a clock. -/
theorem compositeActualV22V23SameBodyEssence :
    featureConceptualEdgeEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    featureConceptualEdgeBase.ideatum (Sum.inr 4) = .essence (4 : Nat) ∧
    featureConceptualEdgeBase.InGod (0 : Nat) (featureConceptualEdgeEpisode.ideaMode (Sum.inr 4)) ∧
    compositeEternalAspect.contributesToMindEssence (Sum.inr 4) (3 : Nat) ∧
    featureConceptualEdgeBase.ExistsNecessarily (featureConceptualEdgeEpisode.ideaMode (Sum.inr 4)) ∧
    (Sum.inr 4 : IdeaCoordinate) ≠ Sum.inl 4 := by
  obtain ⟨g,j,hg,tagj,within,_,_,_⟩ := compositeEternal.V22 (4 : Nat) (taggedFinite 4 (by decide))
  have g0 : g = (0 : Nat) := hg.1.1
  have jeq : j = (Sum.inr 4 : IdeaCoordinate) := essenceTag j 4 tagj
  subst g; subst j
  obtain ⟨b,i,own,tag,_,_,contribution,necessary⟩ :=
    compositeEternal.V23 (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have b4 : b = (4 : Nat) := own.2
  subst b
  have ieq : i = (Sum.inr 4 : IdeaCoordinate) := essenceTag i 4 tag
  subst i
  exact ⟨own,tag,within,contribution,necessary,by intro bad; cases bad⟩

def compositeTemporalActualAffection (h b : Nat) (t : Bool) : Prop :=
  ∃ e o i, featureConceptualEdgeEpisode.directMindObject h b ∧
    compositeImagination.affectAt b e o t ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i

def compositeTemporalMind : EthicaPartV.TemporalMind featureConceptualEdgeEpisode where
  bodyEnduresAt b t := featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase t b
  imaginesAt := ImaginesAt compositeParts compositeImagination
  recallsAt := compositeImagination.remembersAt
  marksActualBodilyAffectionAt := compositeTemporalActualAffection
  b21ImaginationRequiresActualAffection := by
    intro h x b t direct image
    obtain ⟨i,seen,d,o,own,joint,live,rep,other,nature⟩ := image
    have same : d = b := own.2.trans direct.2.symm
    subst d
    have b4 : b = (4 : Nat) := direct.2
    subst b
    cases t with
    | false => exact ⟨x,o,i,direct,⟨joint,live,.inl rfl⟩,seen⟩
    | true =>
      have contributors := joint.2
      rcases contributors with e | e
      · exact ⟨x,o,i,direct,⟨joint,live,.inr (.inr ⟨e.1,rfl,rfl,rfl,rfl⟩)⟩,seen⟩
      · have eq := e.1
        subst x
        exact ⟨(120 : Nat),o,i,direct,⟨joint,live,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩,seen⟩
  b21RecallRequiresActualAffection := by
    intro h x b t direct recalls
    have who : h = (3 : Nat) := direct.1
    have b4 : b = (4 : Nat) := direct.2
    have late : t = (true : Bool) := recalls.2.1
    subst h; subst b; subst t
    exact ⟨(108 : Nat),false,Sum.inl 8,⟨rfl,rfl⟩,
      compositeOperation108.bodily,compositeOperation108.accessible⟩
  b21ActualBodilyAffectionRequiresSameDuration _ _ _ e := by
    obtain ⟨_,_,_,_,aff,_⟩ := e
    exact aff.2.1

theorem compositeActualV21RecallRequiresEnduringBody :
    compositeTemporalMind.recallsAt (3 : Nat) (108 : Nat) true ∧
    compositeTemporalMind.bodyEnduresAt (4 : Nat) true ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (108 : Nat) := by
  have recall := compositeActualDelayedTraceAndAssociation.2.2.2.2
  exact ⟨recall,(EthicaPartV.V21 compositeTemporalMind (3 : Nat) (4 : Nat) (108 : Nat) true ⟨rfl,rfl⟩).2 recall,
    compositeActualDelayedTraceAndAssociation.2.2.1⟩

theorem compositeV21V22EnduringBodyAndEssenceHaveDifferentScopes :
    compositeTemporalMind.recallsAt (3 : Nat) (108 : Nat) true ∧
    compositeTemporalMind.bodyEnduresAt (4 : Nat) true ∧
    (¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (108 : Nat)) ∧
    featureConceptualEdgeEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    featureConceptualEdgeBase.ideatum (Sum.inr 4) = .essence (4 : Nat) ∧
    featureConceptualEdgeBase.ExistsNecessarily (featureConceptualEdgeEpisode.ideaMode (Sum.inr 4)) ∧
    ∀ i : IdeaCoordinate, featureConceptualEdgeBase.ideatum i = .existence (4 : Nat) →
      i ≠ Sum.inr 4 := by
  obtain ⟨recalls,body,absent⟩ := compositeActualV21RecallRequiresEnduringBody
  obtain ⟨own,tag,_,_,necessary,_⟩ := compositeActualV22V23SameBodyEssence
  refine ⟨recalls,body,absent,own,tag,necessary,?_⟩
  intro i represented eq
  subst i
  exact EthicaTarget.noConfusion (represented.symm.trans tag)

/-- Eternity has its own understanding relation. It does not
silently add a sensory appearance of the self's essence.
The recognized bodily seed is the existing II.39 idea. -/
def compositeUnderEternity (h x : Nat) (i : IdeaCoordinate) : Prop :=
  h = 3 ∧ (x = 3 ∨ x = 4) ∧ featureConceptualEdgeBase.ideatum i = .essence x

def compositeRecognizesDependence (h g : Nat) (i : IdeaCoordinate) : Prop :=
  featureConceptualEdgeBase.InGod g h ∧ featureConceptualEdgeBase.ConceivedThroughGod g h ∧
    ∃ x, compositeUnderEternity h x i ∧ featureConceptualEdgeBase.ConceivedThroughGod g x

def compositeAspectKnowledge : EthicaPartV.AspectKnowledge compositeEternalAspect where
  understandsThingUnderEternity := compositeUnderEternity
  throughBodilyDuration h x i := compositeUnderEternity h x i ∧
    featureConceptualEdgeBase.ideatum i = .existence x
  throughBodilyEssence := compositeUnderEternity
  knowsGodThrough := compositeRecognizesDependence
  knowsInGodAndThrough := compositeRecognizesDependence
  b29TemporalGroundAloneCannotExplainThisNecessity _ _ _ knows duration :=
    EthicaTarget.noConfusion (knows.2.2.symm.trans duration.2)
  b29ExhaustiveConstitutiveRoutes _ _ _ _ _ sees _ _ _ _ := .inr sees
  b30RecognizingDivineDependenceInSameIdea _ b _ _ _ _ _ body _ inh cH cB :=
    ⟨⟨inh,cH,b,body,cB⟩,⟨inh,cH,b,body,cB⟩⟩

def compositeEternalKnowledge : EthicaClosed.ThroughVEternalKnowledge where
  toThroughVEternal := compositeEternal
  aspectKnowledge := compositeAspectKnowledge
  derivation := compositeActualDerivation

theorem compositeActualV29ToV31SameAdequateSeed :
    compositeAspectKnowledge.knowsGodThrough (3 : Nat) (0 : Nat) (Sum.inr 4) ∧
    ¬ compositeAspectKnowledge.throughBodilyDuration (3 : Nat) (4 : Nat) (Sum.inr 4) ∧
    compositeActualDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 6) := by
  let F := compositeEternalKnowledge
  have self : compositeUnderEternity (3 : Nat) (3 : Nat) (Sum.inr 3) := ⟨rfl,.inl rfl,rfl⟩
  have body : compositeUnderEternity (3 : Nat) (4 : Nat) (Sum.inr 4) := ⟨rfl,.inr rfl,rfl⟩
  have step := compositeActualII40AndIII01Scope.1
  obtain ⟨g,hg,known,bodily,adequateSeed,adequateConclusion⟩ :=
    F.V31AdequateDerivation (3 : Nat) (4 : Nat) (Sum.inr 4) (Sum.inr 3) (Sum.inr 6)
      [Sum.inr 4] rfl trivial ⟨rfl,rfl⟩ self body step (by simp)
      (fun i mem => (List.mem_singleton.mp mem).symm ▸
        ⟨compositeActualII45ToII47DivineAspect.2.2.2.1,compositeCommonSeedAdequate⟩)
  have eq : g = (0 : Nat) := hg.1.1
  subst g
  exact ⟨known,(F.V29 (3 : Nat) (4 : Nat) (Sum.inr 4) rfl trivial body).1,step,adequateConclusion⟩

/-- One subject recognizes itself and its own body with different
    ideas; ontic dependence of both precedes any recognition claim. -/
theorem compositeV29V30WithDistinctSelfAndOwnBodyIdeas :
    compositeUnderEternity (3 : Nat) (3 : Nat) (Sum.inr 3) ∧
    compositeUnderEternity (3 : Nat) (4 : Nat) (Sum.inr 4) ∧
    (Sum.inr 3 : IdeaCoordinate) ≠ Sum.inr 4 ∧
    featureConceptualEdgeBase.ConceivedThroughGod (0 : Nat) (3 : Nat) ∧
    featureConceptualEdgeBase.ConceivedThroughGod (0 : Nat) (4 : Nat) ∧
    compositeAspectKnowledge.knowsGodThrough (3 : Nat) (0 : Nat) (Sum.inr 4) := by
  obtain ⟨g,hg,_,_,depSelf,_,depBody⟩ := compositeEternalKnowledge.V30DependenceOfMindAndItsBody
    (3 : Nat) (4 : Nat) rfl trivial ⟨rfl,rfl⟩
  have sameGod : g = (0 : Nat) := hg.1.1
  subst g
  exact ⟨⟨rfl,.inl rfl,rfl⟩,⟨rfl,.inr rfl,rfl⟩,
    fun eq => (by decide : (3 : Nat) ≠ 4) (Sum.inr.inj eq),depSelf,depBody,
    compositeActualV29ToV31SameAdequateSeed.1⟩

def compositeDivineFeatureContext :
    EthicaClosed.ThroughVEternalKnowledge.DivineFeatureContext compositeEternalKnowledge :=
  ⟨compositeMotion,compositeInteraction,compositeAffection,compositeEssenceLaws,
    compositeCommon,compositeNotion,compositeDivineKnowledge⟩

private theorem compositeDerivedAction (h : Nat) (i q : IdeaCoordinate)
    (step : compositeActualDerivation.followsInMind [i] q h) :
    compositeAffect.Acts h (featureConceptualEdgeEpisode.ideaMode q) := by
  obtain ⟨_,q6,h3⟩ := step
  subst h; subst q
  exact compositeActualIII01III03ScopedOrigins.1

def compositeIntuitiveCausal :
    EthicaClosed.ThroughVEternalKnowledge.IntuitiveCausalLaws
      compositeEternalKnowledge compositeDivineFeatureContext where
  attributeEssence g a k := g = (0 : Nat) ∧ a = (1 : Nat) ∧ k = (Sum.inr 4 : IdeaCoordinate)
  explainsSingularEssence q x :=
    featureConceptualEdgeBase.ideatum q = .essence x ∧ x = (6 : Nat)
  seedUnderAttribute _ _g _ hg feature _ _ := ⟨(1 : Nat),hg.1.1,hg.1.1,rfl,feature.1⟩
  formalContribution h _ _ _ k q _ _ _ _ _ fromSeed _ :=
    (compositeDerivedAction h k q fromSeed).2.1
  finiteMindSufficesUnderThisAspect h _ _ k q _ _ _ _ _ _ fromSeed _ :=
    (compositeDerivedAction h k q fromSeed).2.2

def compositeFiniteIntuition (h : Nat) (q : IdeaCoordinate) : Prop :=
  compositeActualDerivation.followsInMind [Sum.inr 4] q h ∧
  compositeAffect.Acts h (featureConceptualEdgeEpisode.ideaMode q)

def compositeDivineSelf (g : Nat) (j : IdeaCoordinate) : Prop :=
  featureConceptualEdgeEpisode.comprehensiveIdeaOf j g ∧
  featureConceptualEdgeBase.ExistsNecessarily (featureConceptualEdgeEpisode.ideaMode j) ∧
  featureConceptualEdgeBase.InGod g (featureConceptualEdgeEpisode.ideaMode j)

def compositeLoveVocabulary : EthicaPartV.IntellectualLove featureConceptualEdgeEpisode where
  mindIsFormalCauseQuaEternal := compositeFiniteIntuition
  contemplatesSelf h q := compositeFiniteIntuition h q ∨ compositeDivineSelf h q
  fulfillmentByUnderstanding h q :=
    (compositeFiniteIntuition h q ∧ featureIntellectualGain q) ∨ compositeDivineSelf h q
  seesCauseAsEternal h g q :=
    (g = (0 : Nat) ∧ compositeFiniteIntuition h q) ∨ (g = h ∧ compositeDivineSelf g q)
  notSolelyImaginedAsPresent h q :=
    (compositeFiniteIntuition h q ∨ compositeDivineSelf h q) ∧ q ≠ (Sum.inl 8 : IdeaCoordinate)
  hasEternalGround q := featureConceptualEdgeBase.ideatum q = .essence (6 : Nat)
  eternalLoveAspect q := featureConceptualEdgeBase.ideatum q = .essence (6 : Nat)
  finitePassiveLove h q := compositeAffect.Suffers h (featureConceptualEdgeEpisode.ideaMode q)
  infinitePerfection g := featureConceptualEdgeBase.God g
  intellectualInfinity q := q = (Sum.inl 0 : IdeaCoordinate)
  representsRestrictedActivity h g q j :=
    compositeDivineSelf g j ∧ compositeActualDerivation.followsInMind [Sum.inr 4] q h ∧
      featureConceptualEdgeEpisode.objectiveIncludedIn q j
  directedToHumanQua g h q :=
    ∃ j, compositeDivineSelf g j ∧ compositeActualDerivation.followsInMind [Sum.inr 4] q h ∧
      featureConceptualEdgeEpisode.objectiveIncludedIn q j

def compositeIntuitiveJoy :
    EthicaClosed.ThroughVEternalKnowledge.IntuitiveJoyLaws
      compositeEternalKnowledge compositeDivineFeatureContext compositeIntuitiveCausal where
  love := compositeLoveVocabulary
  fulfilment := by
    intro h g a seed q x root step target adequate caused
    have eq : seed = (Sum.inr 4 : IdeaCoordinate) := root.2.2
    subst seed
    have route : compositeFiniteIntuition h q := ⟨step,compositeDerivedAction h _ q step⟩
    have q6 : q = (Sum.inr 6 : IdeaCoordinate) := step.2.1
    subst q
    exact ⟨.inl route,.inl ⟨route,by unfold featureIntellectualGain; decide⟩⟩
  graspsEternalCause := by
    intro h g episode q known self
    have g0 : g = (0 : Nat) := known.1.elim (fun a => a.1.symm.trans a.2) (fun a => a.2)
    rcases self with human | divine
    · exact .inl ⟨g0,human⟩
    · have h0 := divine.1.2
      subst h; subst g
      exact .inr ⟨rfl,divine⟩
  notPresentImageAlone := by
    intro h g q eternal
    rcases eternal with human | divine
    · exact ⟨.inl human.2,fun bad => Sum.noConfusion (human.2.1.2.1.symm.trans bad)⟩
    · have eq := divine.1
      subst g
      exact ⟨.inr divine.2,fun bad => (by decide : (0 : Nat) ≠ 8) (Sum.inl.inj (divine.2.1.1.symm.trans bad))⟩

def compositeLoveAspects :
    EthicaClosed.ThroughVEternalKnowledge.LoveAspectLaws compositeEternalKnowledge
      compositeDivineFeatureContext compositeIntuitiveCausal compositeIntuitiveJoy where
  derivationHasEternalGround _ _ _ _ _ _ _ _ _ _ target :=
    target.1.trans (congrArg EthicaTarget.essence target.2)
  loveInheritsEternalGround _ _ _ ground _ := ground
  unlimitedPerfection _ hg := hg
  divineSelfConception _ _ _ whole necessary locus _ :=
    ⟨.inr ⟨whole,necessary,locus⟩,.inr ⟨rfl,whole,necessary,locus⟩⟩
  fulfilmentOfDivineSelfConception := by
    intro g j hg self
    rcases self with finite | divine
    · have eq : g = (3 : Nat) := finite.1.2.2
      exact ((by decide : (3 : Nat) ≠ 0) (eq.symm.trans hg.1.1)).elim
    · exact ⟨.inr divine,divine.1.1⟩
  restrictedSelfConception := by
    intro h g i j hg different within through finite eternal whole infinite
    have div : compositeDivineSelf g j := whole.resolve_left (fun route =>
      (by decide : (3 : Nat) ≠ 0) (route.1.2.2.symm.trans hg.1.1))
    have hum : compositeFiniteIntuition h i := finite.resolve_right (fun self =>
      different (self.1.2.trans hg.1.1.symm))
    exact ⟨div,hum.1,⟨⟨(6 : Nat),hum.1.2.1⟩,infinite⟩⟩

theorem compositeActualV35V36SameDerivationDifferentIdeas :
    EthicaPartV.IntellectuallyLoves compositeLoveVocabulary (0 : Nat) (0 : Nat) (Sum.inl 0) ∧
    EthicaPartV.IntellectuallyLoves compositeLoveVocabulary (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    compositeLoveVocabulary.representsRestrictedActivity (3 : Nat) (0 : Nat) (Sum.inr 6) (Sum.inl 0) ∧
    (Sum.inr 6 : IdeaCoordinate) ≠ Sum.inl 0 := by
  let F := compositeEternalKnowledge
  obtain ⟨g,a,seed,j,hg,_,root,whole,inf,route⟩ :=
    F.V36 compositeDivineFeatureContext compositeIntuitiveCausal compositeIntuitiveJoy compositeLoveAspects
      (3 : Nat) (4 : Nat) (Sum.inr 3) (Sum.inr 4) rfl (taggedFinite 3 (by decide))
      ⟨rfl,rfl⟩ ⟨rfl,.inl rfl,rfl⟩ ⟨rfl,.inr rfl,rfl⟩
  have gz : g = (0 : Nat) := hg.1.1
  have s4 : seed = (Sum.inr 4 : IdeaCoordinate) := root.2.2
  have j0 : j = (Sum.inl 0 : IdeaCoordinate) := inf
  subst g; subst seed; subst j
  obtain ⟨finite,_,restriction⟩ := route (Sum.inr 6) (6 : Nat) compositeActualII40AndIII01Scope.1 ⟨rfl,rfl⟩
  exact ⟨whole,finite,restriction,by intro eq; cases eq⟩

theorem compositeActualV36cRestrictedToThisMind :
    compositeLoveVocabulary.directedToHumanQua (0 : Nat) (3 : Nat) (Sum.inr 6) ∧
    ∀ h, compositeLoveVocabulary.directedToHumanQua (0 : Nat) h (Sum.inr 6) → h = (3 : Nat) := by
  have restricted := compositeActualV35V36SameDerivationDifferentIdeas.2.2.1
  exact ⟨⟨Sum.inl 0,restricted⟩,fun _ ⟨_,_,route,_⟩ => route.2.2⟩

/-- The comparative part of V.42 only binds the witnessed
passion 5, and the reduction law is explicitly represented by
coupling. Nothing identifies passion 5 with the act 106. -/
def compositeRestraint (coupled : Bool) (h : Nat) (q : IdeaCoordinate) : Prop :=
  compositeAffect.Acts h (featureConceptualEdgeEpisode.ideaMode q) ∧
    ∃ e, compositeAffect.Suffers h e ∧
      featurePressure coupled true e < featurePressure coupled false e

theorem compositeActualV42WithAndWithoutCoupling :
    EthicaPartV.IntellectuallyLoves compositeLoveVocabulary (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    compositeEthicalVocabulary.VirtuousPower (3 : Nat) (106 : Nat) ∧
    compositeRestraint true (3 : Nat) (Sum.inr 6) ∧
    ¬ compositeRestraint false (3 : Nat) (Sum.inr 6) := by
  have acts := compositeActualIII01III03ScopedOrigins.1
  have undergoes := compositeActualIII01III03ScopedOrigins.2.1
  refine ⟨compositeActualV35V36SameDerivationDifferentIdeas.2.1,
    compositeActualIV22cReasonedActionHasUtilityBasis.1,⟨acts,(5 : Nat),undergoes,by decide⟩,?_⟩
  rintro ⟨_,e,_,decrease⟩
  have same : featurePressure false true e = featurePressure false false e := by
    simp [featurePressure]
  exact (Nat.lt_irrefl _) (same ▸ decrease)

/-- IV.5: two actual bodily contributors and one fragmented
explanatory origin are retained in the same episode. Neither
fact identifies a numerical passion intensity. -/
theorem compositeActualIV05TwoNaturesNotOwnCauseAlone :
    compositeAffection.ideaInvolvesBodyNature (Sum.inl 8) (4 : Nat) ∧
    compositeAffection.ideaInvolvesBodyNature (Sum.inl 8) (120 : Nat) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 8) (5 : Nat) ∧
    compositeDependenceAtEffect.cannotBeConceivedAloneAt (3 : Nat) (5 : Nat) := by
  obtain ⟨i,rep,_,_,_,own,other⟩ := compositeC.II16Perceived compositeAffectionLayer
    (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) rfl trivial (mixedGodAt (O := Bool))
    ⟨rfl,rfl⟩ (compositeBodyAt 120 (by decide) rfl) true compositeOperation120.bodily.1
  have i8 : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  subst i
  exact ⟨own,other,compositeFragmentaryInputRealizesPassion,compositeActualIV04FiniteMindIsExposed.2.1⟩

/-- This stronger cause concerns the mind's finite persistence (IV.3)
but is not an extended bodily contributor to the selected passion.
The unguarded IV.6 bridge cannot use it as though it were one. -/
theorem compositeIV06NotEveryStrongerCauseIsBodilyContributor :
    compositeEthicalVocabulary.eligibleSingular (7 : Nat) ∧
    compositeExternalPower.stronger (3 : Nat) (7 : Nat) ∧
    ¬ ∃ b o, featureConceptualEdgeEpisode.directMindObject (3 : Nat) b ∧
      compositeMotion.jointlyDeterminesEffect b (7 : Nat) o := by
  refine ⟨taggedFinite 7 (by decide),(by change (3 : Nat) < 7; decide),?_⟩
  rintro ⟨b,o,own,joint⟩
  exact joint.2.elim (fun e => (by decide : (7 : Nat) ≠ 108) e.1)
    (fun e => (by decide : (7 : Nat) ≠ 120) e.1)

/-- The same occurrence is independently retained in its explanation;
a transition of explanatory stage is not numerical identity of the
old passive effect and the new act. -/
def compositeGovernsEpisode (coupled : Bool) : Prop :=
  compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 8) (5 : Nat) ∧
  compositeActualDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
  compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
  featurePressure coupled true (5 : Nat) < featurePressure coupled false (5 : Nat)

theorem compositeActualV03RegulationWithDistinctEffects :
    compositeGovernsEpisode true ∧ ¬ compositeGovernsEpisode false ∧
    compositeAffect.Suffers (3 : Nat) (5 : Nat) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4) ∧
    (5 : Nat) ≠ 106 := by
  have active := compositeActualIII01III03ScopedOrigins.1
  have passive := compositeActualIII01III03ScopedOrigins.2.1
  exact ⟨⟨compositeFragmentaryInputRealizesPassion,compositeActualII40AndIII01Scope.1,active,by decide⟩,
    fun failed => (Nat.lt_irrefl 2) failed.2.2.2,passive,compositeCommonSeedAdequate,by decide⟩

/-- The countermeasure's embodied attribution is derived by II.6,
while actual compatibility with a drop in passive intensity
requires the independent coupling flag. This does not identify
a transition in the body with a mental state. -/
theorem compositeActualIV07ScopedCountermeasure :
    featureConceptualEdgeBase.causes (108 : Nat) (.operation (4 : Nat) false) ∧
    featureConceptualEdgeEpisode.formalCauseAsAttribute (0 : Nat) (1 : Nat) (.existence (108 : Nat)) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) compositeOperation108.i ∧
    featurePressure true true (5 : Nat) < featurePressure true false (5 : Nat) ∧
    ¬ featurePressure false true (5 : Nat) < featurePressure false false (5 : Nat) := by
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have body : featureConceptualEdgeEpisode.Body (108 : Nat) := compositeBodyAt 108 (by decide) rfl
  have formal := (EthicaPartII.Extended.II06 featureExtendedI compositeC.toThroughII.II
    (0 : Nat) (108 : Nat) (1 : Nat) hg trivial body.1 rfl ⟨by decide,rfl⟩).1
  exact ⟨.inl featureParallelEdgesRemainActual.1,formal,compositeOperation108.accessible,by decide,by decide⟩


/-- In the same body-4 episode, opposed orientations toward 108
are compatible with the old passion's intensity remaining unchanged.
Sharing the object is not the stronger, inhibiting relation of IV.7. -/
theorem compositeIII17OppositionDoesNotGiveIV07Restraint :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .sadness ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) compositeOperation108.i ∧
    ¬ featurePressure false true (5 : Nat) < featurePressure false false (5 : Nat) := by
  have both := compositeActualIII17SameObjectOpposedOrientations
  have tested := compositeActualIV07ScopedCountermeasure
  exact ⟨both.1,both.2.1,tested.2.2.1,tested.2.2.2.2⟩

/-- Same bodily order and presentation in two comparisons: the
scale for affective strength is independent of the body's order.
One may additionally witness the mental comparison and coupling;
neither follows from the body order or the perception. -/
def compositeIV07BodilyMeasure (o : Bool) : Nat := if o then 2 else 4

def compositeIV07BodyOrder : Prop :=
    featureConceptualEdgeBase.causes (120 : Nat) (.operation (4 : Nat) true) ∧
    featureConceptualEdgeBase.causes (108 : Nat) (.operation (4 : Nat) false) ∧
    compositeIV07BodilyMeasure true < compositeIV07BodilyMeasure false ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) compositeOperation108.i

def compositeIV07MentalOrder (before response : Nat) : Prop := before < response

theorem compositeIV07IndependentOrders :
    compositeIV07BodyOrder ∧
    compositeIV07MentalOrder 2 3 ∧ featurePressure true true (5 : Nat) < featurePressure true false (5 : Nat) ∧
    ¬ compositeIV07MentalOrder 2 2 ∧ ¬ featurePressure false true (5 : Nat) < featurePressure false false (5 : Nat) := by
  have counter := compositeActualIV07ScopedCountermeasure
  exact ⟨⟨compositeActualIII02NoCrossDetermination.1,counter.1,by decide,counter.2.2.1⟩,
    by change (2 : Nat) < 3; decide,counter.2.2.2.1,by change ¬ (2 : Nat) < 2; decide,counter.2.2.2.2⟩

theorem compositeIV07SameIdeaNoStrictComparison
    (ideaRank : IdeaCoordinate → Nat) :
    ¬ ideaRank compositeOperation120.i < ideaRank compositeOperation108.i :=
  Nat.lt_irrefl (ideaRank (Sum.inl 8))

/-- These are all 36 registered proposition terms on the same
instantiated Part I theory, not 36 rounds of independent semantic
validation of the interpretation. -/
theorem compositePartI01 : featureExtendedI.val.val.I01Statement := EthicaPartI.Extended.I01 featureExtendedI
theorem compositePartI02 : featureExtendedI.val.val.I02Statement := EthicaPartI.Extended.I02 featureExtendedI
theorem compositePartI03 : featureExtendedI.val.val.I03Statement := EthicaPartI.Extended.I03 featureExtendedI
theorem compositePartI04 : featureExtendedI.val.val.I04Statement := EthicaPartI.Extended.I04 featureExtendedI
theorem compositePartI05 : featureExtendedI.val.val.I05Statement := EthicaPartI.Extended.I05 featureExtendedI
theorem compositePartI06 : featureExtendedI.val.val.I06Statement := EthicaPartI.Extended.I06 featureExtendedI
theorem compositePartI07 : featureExtendedI.val.val.I07Statement := EthicaPartI.Extended.I07 featureExtendedI
theorem compositePartI08 : featureExtendedI.val.val.I08Statement := EthicaPartI.Extended.I08 featureExtendedI
theorem compositePartI09 : featureExtendedI.val.val.I09Statement := EthicaPartI.Extended.I09 featureExtendedI
theorem compositePartI10 : featureExtendedI.val.val.I10Statement := EthicaPartI.Extended.I10 featureExtendedI
theorem compositePartI11 : featureExtendedI.val.val.I11Statement := EthicaPartI.Extended.I11 featureExtendedI
theorem compositePartI12 : featureExtendedI.val.val.I12Statement := EthicaPartI.Extended.I12 featureExtendedI
theorem compositePartI13 : featureExtendedI.val.val.I13Statement := EthicaPartI.Extended.I13 featureExtendedI
theorem compositePartI14 : featureExtendedI.val.val.I14Statement := EthicaPartI.Extended.I14 featureExtendedI
theorem compositePartI15 : featureExtendedI.val.val.I15Statement := EthicaPartI.Extended.I15 featureExtendedI
theorem compositePartI16 : featureExtendedI.val.val.I16Statement := EthicaPartI.Extended.I16 featureExtendedI
theorem compositePartI17 : featureExtendedI.val.val.I17Statement := EthicaPartI.Extended.I17 featureExtendedI
theorem compositePartI18 : featureExtendedI.val.val.I18Statement := EthicaPartI.Extended.I18 featureExtendedI
theorem compositePartI19 : featureExtendedI.val.val.I19Statement := EthicaPartI.Extended.I19 featureExtendedI
theorem compositePartI20 : featureExtendedI.val.val.I20Statement := EthicaPartI.Extended.I20 featureExtendedI
theorem compositePartI21 : featureExtendedI.val.val.I21Statement := EthicaPartI.Extended.I21 featureExtendedI
theorem compositePartI22 : featureExtendedI.val.val.I22Statement := EthicaPartI.Extended.I22 featureExtendedI
theorem compositePartI23 : featureExtendedI.val.val.I23Statement := EthicaPartI.Extended.I23 featureExtendedI
theorem compositePartI24 : featureExtendedI.val.val.I24Statement := EthicaPartI.Extended.I24 featureExtendedI

/-- On the same actual human, being produced and having no
    self-cause are compatible with a definite intrinsic absence
    reading. The absence comes from II.A1, not from production. -/
theorem compositeI24IIA1ProductionAndIntrinsicAbsence :
    featureConceptualEdgeBase.produces (0 : Nat) (3 : Nat) ∧
    ¬ featureConceptualEdgeBase.SelfCause (3 : Nat) ∧
    ¬ featureConceptualEdgeEpisode.intrinsicExists true (3 : Nat) := by
  have ne : (3 : Nat) ≠ 0 := by decide
  have produced : featureConceptualEdgeBase.produces (0 : Nat) (3 : Nat) := ⟨rfl,ne⟩
  obtain ⟨_,w,_,_,_,absent⟩ := (featureJointThroughII.II.val.property.a1 (3 : Nat) rfl).2
  have atTrue : w = true := by
    cases w
    · exact (absent (.inl rfl)).elim
    · rfl
  exact ⟨produced,compositePartI24 (0 : Nat) (3 : Nat) (mixedGodAt (O := Bool)) ne produced,
    atTrue ▸ absent⟩

theorem compositePartI25 : featureExtendedI.val.val.I25Statement := EthicaPartI.Extended.I25 featureExtendedI
/-- Check the two I.25 proof routes on a single actual bearer,
    with I.24c providing the separate duration target. -/
theorem compositeI24cI25SameObjectDistinctTargets :
    featureConceptualEdgeBase.ultimateConserves (0 : Nat) (3 : Nat) ∧
    featureConceptualEdgeBase.causes (0 : Nat) (.duration (3 : Nat)) ∧
    featureConceptualEdgeBase.causes (0 : Nat) (.existence (3 : Nat)) ∧
    featureConceptualEdgeBase.causes (0 : Nat) (.essence (3 : Nat)) ∧
    featureConceptualEdgeBase.followsFromNature (0 : Nat) (3 : Nat) := by
  have god := mixedGodAt (O := Bool)
  have ne : (3 : Nat) ≠ 0 := by decide
  have produced : featureConceptualEdgeBase.produces (0 : Nat) (3 : Nat) := ⟨rfl,ne⟩
  have c := EthicaPartI.Extended.I24c featureExtendedI (0 : Nat) (3 : Nat) god ne trivial produced
  obtain ⟨g,hg,each⟩ := compositePartI25
  obtain ⟨d,hd,other⟩ := EthicaPartI.Extended.I25ScholFromI16 featureExtendedI
  have g0 : g = (0 : Nat) := hg.1.1
  have d0 : d = (0 : Nat) := hd.1.1
  subst g; subst d
  have scope := featureExtendedI.property.b18ActualEffectInIntellectScope (0 : Nat) (3 : Nat) god trivial ne
  exact ⟨c.2.2.1,c.2.2.2,(each (3 : Nat) trivial ne).1,(other (3 : Nat) trivial ne).2,
    (EthicaPartI.Extended.I16 featureExtendedI (0 : Nat) god).1 (3 : Nat) scope⟩

theorem compositePartI26 : featureExtendedI.val.val.I26Statement := EthicaPartI.Extended.I26 featureExtendedI
theorem compositePartI27 : featureExtendedI.val.val.I27Statement := EthicaPartI.Extended.I27 featureExtendedI
/-- The stronger local explanation is available on the shared
    Extended model, without claiming it follows from I.27. -/
theorem compositeI27ActualDeterminerIsOperative :
    featureConceptualEdgeBase.determinesThis (0 : Nat) (3 : Nat) false ∧
      featureConceptualEdgeBase.Given featureConceptualEdgeBase.actualCase
        (0 : Nat) (.operation (3 : Nat) false) ∧
      ¬ featureConceptualEdgeBase.SuccessfullyUndoes featureConceptualEdgeBase.actualCase (3 : Nat) false := by
  obtain ⟨g,god,determines,_⟩ := compositePartI26
  have zero : g = (0 : Nat) := god.1.1
  subst g
  have adm := featureExtendedI.property.b13ActualCaseAdmissible
  have fixed := determines _ (3 : Nat) false adm trivial
  exact ⟨fixed,featureExtendedI.property.b27DivineDeterminationIsOperative (0 : Nat) _
    (3 : Nat) false god adm fixed,compositePartI27 (0 : Nat) _ (3 : Nat) false god adm fixed⟩

theorem compositePartI28 : featureExtendedI.val.val.I28Statement := EthicaPartI.Extended.I28 featureExtendedI
theorem compositePartI29 : featureExtendedI.val.val.I29Statement := EthicaPartI.Extended.I29 featureExtendedI
theorem compositePartI30 : featureExtendedI.val.val.I30Statement := EthicaPartI.Extended.I30 featureExtendedI
theorem compositePartI31 : featureExtendedI.val.val.I31Statement := EthicaPartI.Extended.I31 featureExtendedI
theorem compositePartI32 : featureExtendedI.val.val.I32Statement := EthicaPartI.Extended.I32 featureExtendedI
theorem compositePartI33 : featureExtendedI.val.val.I33Statement := EthicaPartI.Extended.I33 featureExtendedI
/-- The joined model uses both directions at an actual pair:
    I.33 gives order equality, and only then can the local B100
    implication be recovered without selecting a second God. -/
theorem compositeI33EqualOrderAtActualPair :
    featureConceptualEdgeBase.sameDivineOrder false true ∧
    (¬ featureConceptualEdgeBase.sameDivineOrder false true →
      ∃ d, featureConceptualEdgeBase.God d ∧ d ≠ (0 : Nat)) := by
  obtain ⟨_,_,all⟩ := compositePartI33
  have same := (all false true trivial trivial).1
  have god := mixedGodAt (O := Bool)
  have actual (d : Nat) (hd : featureConceptualEdgeBase.God d) :
      featureConceptualEdgeBase.Exists d :=
    EthicaPartI.Extended.I11GivenCandidate featureExtendedI d hd
      featureConceptualEdgeBase.actualCase featureExtendedI.property.b13ActualCaseAdmissible
  exact ⟨same,(EthicaPartI.Audit.i33B100AtPairIffSameOrder featureConceptualEdgeBase
    (0 : Nat) false true god actual (EthicaPartI.Extended.I14c1 featureExtendedI)).mpr same⟩

theorem compositePartI34 : featureExtendedI.val.val.I34Statement := EthicaPartI.Extended.I34 featureExtendedI
theorem compositePartI35 : featureExtendedI.val.val.I35Statement := EthicaPartI.Extended.I35 featureExtendedI
theorem compositePartI36 : featureExtendedI.val.val.I36Statement := EthicaPartI.Extended.I36 featureExtendedI

/-- Actual witnesses for both II.1 and II.2 from the same Part I
instance. The finite thought and finite body force distinct attributes. -/
theorem compositeActualII01II02DistinctAttributes :
    featureConceptualEdgeBase.AttributeOf (2 : Nat) (0 : Nat) ∧
    featureConceptualEdgeBase.thoughtAttribute (2 : Nat) ∧
    featureConceptualEdgeBase.AttributeOf (1 : Nat) (0 : Nat) ∧
    featureConceptualEdgeEpisode.extendsAttribute (1 : Nat) ∧ (2 : Nat) ≠ 1 := by
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  obtain ⟨a,ga,ta,allThought⟩ := EthicaPartII.Extended.II01 featureExtendedI featureJointThroughII.II (0 : Nat) hg
  obtain ⟨b,gb,eb,allExtension⟩ := EthicaPartII.Extended.II02 featureExtendedI featureJointThroughII.II (0 : Nat) hg
  have af := allThought (106 : Nat) featureJointPreservesTwoActualAttributes.2.1
  have bf := allExtension (8 : Nat) (.inl rfl)
  have ae : a = (2 : Nat) := af.2.trans (by decide : occurrenceAttribute 106 = 2)
  have be : b = (1 : Nat) := bf.2.trans (by decide : occurrenceAttribute 8 = 1)
  exact ⟨ae ▸ ga,ae ▸ ta,be ▸ gb,be ▸ eb,by decide⟩

theorem compositeActualII04UniqueComprehensiveIdea :
    featureConceptualEdgeEpisode.comprehensiveIdeaOf (Sum.inl 0) (0 : Nat) ∧
    ∀ j, featureConceptualEdgeEpisode.comprehensiveIdeaOf j (0 : Nat) →
      (Sum.inl 0 : IdeaCoordinate) = j := by
  obtain ⟨i,full,_,unique⟩ := featureJointThroughII.II04 (0 : Nat) (mixedGodAt (O := Bool))
  have same := full.1
  subst i
  exact ⟨full,unique⟩

/-- Keep the common carrier, denotation, mode map and content.
    Admit one additional token as a comprehensive candidate, and
    test which of the II.4 conditions really rules it out. -/
def featureEpisodeWithTwoComprehensiveCandidates :
    EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { featureConceptualEdgeEpisode with comprehensiveIdeaOf := fun i g =>
      (i = (Sum.inl 0 : IdeaCoordinate) ∨ i = (Sum.inl 8 : IdeaCoordinate)) ∧ g = (0 : Nat) }

theorem featureEpisodeWithTwoComprehensiveCandidatesCore :
    featureEpisodeWithTwoComprehensiveCandidates.CoreLaws := by
  have h := featureRepairedPartIICore
  exact ⟨h.d2,h.d3,h.d5,h.d6,h.a1,h.a2,h.a3,h.a4,h.a5⟩

theorem featureTwoComprehensiveCandidatesContentLaws :
    EthicaClosed.ComprehensiveContentLaws featureExtendedI featureEpisodeWithTwoComprehensiveCandidates := by
  refine ⟨fun _ _ _ => ⟨(1 : Nat),rfl,trivial⟩,?_⟩
  intro g _ _ hg _ _ _ _ y
  constructor
  · intro _
    by_cases zero : y = (0 : Nat)
    · exact .inl (zero.trans hg.1.1.symm)
    · exact .inr ⟨zero,hg.1.1,zero⟩
  · intro _; trivial

theorem featureTwoComprehensiveCandidatesOriginalExistenceBridge :
    ∀ g a, featureConceptualEdgeBase.God g → featureConceptualEdgeBase.AttributeOf a g →
      featureConceptualEdgeBase.thoughtAttribute a →
      (∀ x, featureConceptualEdgeBase.inIntellectScope x → featureConceptualEdgeBase.followsFromNature g x) →
      ∃ i, featureEpisodeWithTwoComprehensiveCandidates.comprehensiveIdeaOf i g ∧
        featureConceptualEdgeBase.conceivedInPowerOf (featureEpisodeWithTwoComprehensiveCandidates.ideaMode i) g ∧
        featureConceptualEdgeBase.Mode (featureEpisodeWithTwoComprehensiveCandidates.ideaMode i) := by
  intro g a god attr thought consequences
  obtain ⟨i,root,power,mode⟩ := featureRepairedPartIIInitialBridges.b03ThoughtAndNatureConsequencesYieldComprehensiveCandidate
    g a god attr thought consequences
  exact ⟨i,⟨.inl root.1,root.2⟩,power,mode⟩

/-- Equal fixed content and necessarily existing formal modes
    do not imply equality of formal modes or of idea tokens. -/
theorem compositeII04FixedContentAllowsTwoActualCandidates :
    EthicaClosed.ComprehensiveContentLaws featureExtendedI featureEpisodeWithTwoComprehensiveCandidates ∧
    featureEpisodeWithTwoComprehensiveCandidates.CoreLaws ∧
    ∃ i j, featureEpisodeWithTwoComprehensiveCandidates.comprehensiveIdeaOf i (0 : Nat) ∧
      featureEpisodeWithTwoComprehensiveCandidates.comprehensiveIdeaOf j (0 : Nat) ∧
      featureConceptualEdgeBase.ExistsNecessarily (featureEpisodeWithTwoComprehensiveCandidates.ideaMode i) ∧
      featureConceptualEdgeBase.ExistsNecessarily (featureEpisodeWithTwoComprehensiveCandidates.ideaMode j) ∧
      featureEpisodeWithTwoComprehensiveCandidates.comprehensiveContent i =
        featureEpisodeWithTwoComprehensiveCandidates.comprehensiveContent j ∧
      featureEpisodeWithTwoComprehensiveCandidates.ideaMode i ≠
        featureEpisodeWithTwoComprehensiveCandidates.ideaMode j ∧ i ≠ j := by
  let V := featureEpisodeWithTwoComprehensiveCandidates
  let L := featureTwoComprehensiveCandidatesContentLaws
  let i : IdeaCoordinate := Sum.inl 0
  let j : IdeaCoordinate := Sum.inl 8
  have hi : V.comprehensiveIdeaOf i (0 : Nat) := ⟨.inl rfl,rfl⟩
  have hj : V.comprehensiveIdeaOf j (0 : Nat) := ⟨.inr rfl,rfl⟩
  have ne : i ≠ j := fun eq => (by decide : (0 : Nat) ≠ 8) (Sum.inl.inj eq)
  have god := mixedGodAt (O := Bool)
  obtain ⟨P,_,same⟩ := L.uniqueContent (0 : Nat) god ⟨i,hi⟩
  exact ⟨L,featureEpisodeWithTwoComprehensiveCandidatesCore,i,j,hi,hj,
    EthicaPartI.Extended.I35 featureExtendedI (0 : Nat) (V.ideaMode i) god rfl,
    EthicaPartI.Extended.I35 featureExtendedI (0 : Nat) (V.ideaMode j) god rfl,
    (same i hi).trans (same j hj).symm,
    fun eq => ne (occurrenceModeInjective eq),ne⟩

theorem compositeII04IdentityBridgeFailsDespiteContentLaws :
    ¬ EthicaPartII.BridgeAxioms featureEpisodeWithTwoComprehensiveCandidates := by
  intro bridges
  obtain ⟨_,_,i,j,hi,hj,_,_,content,_,distinct⟩ :=
    compositeII04FixedContentAllowsTwoActualCandidates
  exact distinct (bridges.b04SameComprehensiveContentSeparatesIdeaTokens
    (0 : Nat) i j (mixedGodAt (O := Bool)) hi hj (fun y => by rw [content]))

/-- These fields survive the change in designation because none
    inspects that predicate. This is not an inhabitant of the
    full Part II bridge record on the two-candidate interpretation. -/
def featureTwoCandidateFormalIdeas :
    EthicaClosed.CandidateNeutralIdeaLaws featureExtendedI featureEpisodeWithTwoComprehensiveCandidates :=
  ⟨featureRepairedPartIIInitialBridges.b05ActualFormalIdeaIsAParticularThought,
    EthicaPartII.Extended.II01 featureExtendedI featureJointThroughII.II,
    featureRepairedPartIIInitialBridges.b06AssignedAttributeCorrespondsToConcept,
    featureRepairedPartIIInitialBridges.b06SelfConceivedAttributeExcludesOtherAttributeFromMode,
    featureRepairedPartIIInitialBridges.b06AttributedModeHasFormalCauseQuaAttribute,
    featureRepairedPartIIInitialBridges.b06AttributedCauseControlsAttributeOfConcept⟩

/-- Candidate uniqueness can fail while both formal explanations
    survive. God 0 is both the first represented bearer and an
    actual existence cause of its idea-mode, but not qua ideatum. -/
theorem compositeII05TwoCandidatesSameThoughtRole :
    let V := featureEpisodeWithTwoComprehensiveCandidates
    let E := EthicaClosed.FormalExplanationLaws.attributeReading V
    V.comprehensiveIdeaOf (Sum.inl 0) (0 : Nat) ∧ V.comprehensiveIdeaOf (Sum.inl 8) (0 : Nat) ∧
    V.ideaMode (Sum.inl 0) ≠ V.ideaMode (Sum.inl 8) ∧
    E.explains (0 : Nat) (.asAttribute (2 : Nat)) (V.ideaMode (Sum.inl 0)) ∧
    E.explains (0 : Nat) (.asAttribute (2 : Nat)) (V.ideaMode (Sum.inl 8)) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 0) = .existence (0 : Nat) ∧
    featureConceptualEdgeBase.causes (0 : Nat) (.existence (V.ideaMode (Sum.inl 0))) ∧
    ¬ E.explains (0 : Nat) (.asRepresented (.existence (0 : Nat))) (V.ideaMode (Sum.inl 0)) := by
  intro V E
  have god := mixedGodAt (O := Bool)
  obtain ⟨a,ta,cause,role,_,only⟩ :=
    featureTwoCandidateFormalIdeas.II05ForActualIdea E (0 : Nat) (Sum.inl 0) god trivial
  obtain ⟨b,tb,_,other,_,_⟩ :=
    featureTwoCandidateFormalIdeas.II05ForActualIdea E (0 : Nat) (Sum.inl 8) god trivial
  have a2 : a = (2 : Nat) := ta
  have b2 : b = (2 : Nat) := tb
  have separate : V.ideaMode (Sum.inl 0) ≠ V.ideaMode (Sum.inl 8) := fun eq =>
    (by decide : (0 : Nat) ≠ 8) (Sum.inl.inj (occurrenceModeInjective eq))
  exact ⟨⟨.inl rfl,rfl⟩,⟨.inr rfl,rfl⟩,separate,a2 ▸ role,b2 ▸ other,rfl,cause,only (0 : Nat)⟩

theorem compositeActualII05II06FormalAndBodilyCauses :
    featureJointThroughII.explanation.explains (0 : Nat) (.asAttribute (2 : Nat))
      (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6)) ∧
    (∀ d, ¬ featureJointThroughII.explanation.explains d (.asRepresented (.essence (6 : Nat)))
      (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6))) ∧
    featureConceptualEdgeEpisode.formalCauseAsAttribute (0 : Nat) (1 : Nat) (.existence (8 : Nat)) ∧
    ¬ featureConceptualEdgeEpisode.formalCauseAsAttribute (0 : Nat) (2 : Nat) (.existence (8 : Nat)) := by
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  obtain ⟨a,ta,via,_,no⟩ := featureJointThroughII.II05 (0 : Nat) (Sum.inr 6) hg trivial
  have a2 : a = (2 : Nat) := ta
  have body : featureConceptualEdgeEpisode.Body (8 : Nat) := compositeBodyAt 8 (by decide) rfl
  have attr := featureJointThroughII.II06 (0 : Nat) (8 : Nat) (1 : Nat) hg trivial body.1 rfl
    ⟨by decide,rfl⟩
  exact ⟨a2 ▸ via,no,attr.1,attr.2.1 (2 : Nat) (by change (2 : Nat) ≠ 1; decide)⟩

/-- Two kinds of causality must still be kept apart: II.7 links
two existence-ideata, not a tag for the embodied operation itself. -/
theorem compositeActualII07AlignedExistenceTargets :
    featureConceptualEdgeBase.causes (4 : Nat) (.existence (8 : Nat)) ∧
    featureConceptualEdgeEpisode.ideaConnection (Sum.inl 4) (Sum.inl 8) ∧
    (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4) ≠ (4 : Nat)) ∧
    ¬ ∃ i, featureConceptualEdgeBase.ideatum i = .operation (4 : Nat) false := by
  have cause := featureJointPreservesTwoActualAttributes.2.2.2.2.2.2.1
  have connection := (EthicaPartII.Extended.II07 featureExtendedI featureJointThroughII.II
    (4 : Nat) (8 : Nat) (Sum.inl 4) (Sum.inl 8) rfl rfl).mp cause
  exact ⟨cause,connection,by change (223 : Nat) ≠ 4; decide,compositeII07OperationHasNoOrdinaryIdeaTag 4 false⟩

/-- A section on this concrete model picks the ordinary existence
    tag, preserving the same middle token for both adjacent edges. -/
def compositeExistenceTagSection : featureJointThroughII.ExistenceTagSection :=
  fun x => ⟨Sum.inl x.val,rfl⟩

theorem compositeII07CoherentPathNotFormalPredecessorPath :
    EthicaClosed.ThroughII.Path featureConceptualEdgeEpisode.ideaConnection
      (Sum.inl 108) (Sum.inl 8) ∧
    featureConceptualEdgeEpisode.ideaConnection (Sum.inl 108) (Sum.inl 4) ∧
    featureConceptualEdgeEpisode.ideaConnection (Sum.inl 4) (Sum.inl 8) ∧
    ¬ featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode (Sum.inl 108))
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4))) := by
  let F := featureJointThroughII
  let x : F.ActualObject := ⟨(108 : Nat),trivial⟩
  let y : F.ActualObject := ⟨(4 : Nat),trivial⟩
  let z : F.ActualObject := ⟨(8 : Nat),trivial⟩
  have first : F.I.val.val.causes x.val (.existence y.val) :=
    .inl (.inl (.inr ⟨by decide,rfl⟩))
  have second : F.I.val.val.causes y.val (.existence z.val) :=
    compositeActualII07AlignedExistenceTargets.1
  have path := F.II07LiftAlongTagSection compositeExistenceTagSection x z
    (.cons (y := y) first (.edge second))
  have middle := (EthicaPartII.Extended.II07 F.I F.II x.val y.val
    (compositeExistenceTagSection x).val (compositeExistenceTagSection y).val
    (compositeExistenceTagSection x).property (compositeExistenceTagSection y).property).mp first
  refine ⟨path,middle,compositeActualII07AlignedExistenceTargets.2.1,?_⟩
  intro falseFormal
  have old := compositeFormalExistenceOnly (occurrenceMode (Sum.inl 108)) (Sum.inl 4) falseFormal
  change (((635 : Nat) = 0 ∨ (3 ≤ (223 : Nat) ∧ (635 : Nat) = 227)) ∨ False) at old
  rcases old with ((zero | ⟨_,wrong⟩) | impossible)
  · exact (by decide : (635 : Nat) ≠ 0) zero
  · exact (by decide : (635 : Nat) ≠ 227) wrong
  · exact impossible

def compositeTaggedActualExistenceOperation (x : Nat) (finite : 3 ≤ x) :
    featureJointThroughII.TaggedOperativeIdea featureConceptualEdgeBase.actualCase :=
  ⟨⟨(Sum.inl x,false),⟨x,rfl,taggedFinite x finite⟩,trivial⟩,⟨x,trivial⟩,rfl⟩

/-- The reverse nonimplication at the same endpoint as the II.7
    lift. Mode 227 is a formal predecessor of 223 while their
    represented objects, 6 and 4, have no corresponding edge. -/
theorem compositeII09FormalPredecessorNotII07Edge :
    let p := compositeTaggedActualExistenceOperation 6 (by decide)
    let q := compositeTaggedActualExistenceOperation 4 (by decide)
    FormalIdeaPredecessor featureConceptualEdgeEpisode featureConceptualEdgeBase.actualCase
      p.state q.state ∧
    ¬ featureConceptualEdgeBase.causes (6 : Nat) (.existence (4 : Nat)) ∧
    ¬ featureConceptualEdgeEpisode.ideaConnection (Sum.inl 6) (Sum.inl 4) := by
  intro p q
  have formal : FormalIdeaPredecessor featureConceptualEdgeEpisode featureConceptualEdgeBase.actualCase
      p.state q.state :=
    ⟨(by change (227 : Nat) ≠ 223; decide),
      .inl (.inl (.inr ⟨by decide,rfl⟩)),
      .inr ⟨by decide,rfl⟩⟩
  have notCausal : ¬ featureConceptualEdgeBase.causes (6 : Nat) (.existence (4 : Nat)) := by
    intro causal
    change (((6 : Nat) = 0 ∨ (3 ≤ (4 : Nat) ∧ (6 : Nat) = 108)) ∨ False) ∨
      ((4 : Nat) = 4 ∧ ((6 : Nat) = 112 ∨ (6 : Nat) = 116)) at causal
    rcases causal with (((zero | ⟨_,x⟩) | impossible) | ⟨_,y | z⟩)
    · exact (by decide : (6 : Nat) ≠ 0) zero
    · exact (by decide : (6 : Nat) ≠ 108) x
    · exact impossible
    · exact (by decide : (6 : Nat) ≠ 112) y
    · exact (by decide : (6 : Nat) ≠ 116) z
  exact ⟨formal,notCausal,fun link => notCausal
    ((EthicaPartII.Extended.II07 featureExtendedI featureJointThroughII.II
      (6 : Nat) (4 : Nat) (Sum.inl 6) (Sum.inl 4) rfl rfl).mpr link)⟩

/-- At 4→8 both edge roles are independently verified. Now the
    typed projection of this displayed formal step is valid. -/
theorem compositeII09AlignedStepProjectsToActualBodyEdge :
    let p := compositeTaggedActualExistenceOperation 4 (by decide)
    let q := compositeTaggedActualExistenceOperation 8 (by decide)
    FormalIdeaPredecessor featureConceptualEdgeEpisode featureConceptualEdgeBase.actualCase p.state q.state ∧
    EthicaClosed.ThroughII.Path
      (fun x y : featureJointThroughII.ActualObject => featureConceptualEdgeBase.causes x.val (.existence y.val))
      p.target q.target := by
  intro p q
  have formal : FormalIdeaPredecessor featureConceptualEdgeEpisode featureConceptualEdgeBase.actualCase
      p.state q.state :=
    ⟨(by change (223 : Nat) ≠ 219; decide),
      .inl (.inl (.inr ⟨by decide,rfl⟩)),
      .inr ⟨by decide,rfl⟩⟩
  exact ⟨formal,featureJointThroughII.II09ProjectAlignedFormalPath _ p q
    (.edge ⟨formal,compositeActualII07AlignedExistenceTargets.2.1⟩)⟩

theorem compositeActualII09II12SameCausalAndPerceptualAnchor :
    featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) false ∧
    featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4))
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 8))) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) := by
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  obtain ⟨j,p,occ,linked,tag,formal⟩ := EthicaPartII.Extended.II09cConditional
    featureExtendedI featureJointThroughII.II featureJointFiniteIdeas featureJointOccurrences
    (0 : Nat) (4 : Nat) hg (taggedFinite 4 (by decide)) false rfl (Sum.inl 4) rfl
  have j8 := occ.1
  have p4 := existenceTag p 4 tag
  obtain ⟨i,rep,seen⟩ := EthicaPartII.Extended.II12ForPrimary featureExtendedI featureJointThroughII.II
    featureJointHumanOrigin featureJointMindConstitution featureJointMindPart
    featureJointFiniteIdeas featureJointOccurrences
    (3 : Nat) (0 : Nat) (4 : Nat) rfl trivial hg (Sum.inl 4) ⟨rfl,rfl⟩ rfl
    (taggedFinite 4 (by decide)) false rfl
  have i8 := rep.1
  exact ⟨j8 ▸ occ,(j8 ▸ (p4 ▸ formal)),i8 ▸ seen⟩

theorem compositeActualII10II11SubstanceAndPrimaryIdeaDistinct :
    ¬ featureConceptualEdgeEpisode.EssentialByDoubleDependence (0 : Nat) (3 : Nat) ∧
    featureConceptualEdgeEpisode.primaryIdeaFor (Sum.inl 4) (3 : Nat) ∧
    featureConceptualEdgeBase.Exists (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4)) ∧
    featureConceptualEdgeBase.FiniteDeterminate (4 : Nat) := by
  obtain ⟨i,x,primary,live,tag,finite⟩ := EthicaPartII.Extended.II11 featureExtendedI
    featureJointThroughII.II featureJointHumanOrigin featureJointMindConstitution (3 : Nat) rfl trivial
  have i4 := primary.1
  subst i
  have x4 : x = (4 : Nat) := Sum.inl.inj (existenceTag (Sum.inl 4) x tag).symm
  subst x
  exact ⟨EthicaPartII.Extended.II10 featureExtendedI featureJointThroughII.II
    featureJointHumanOrigin (3 : Nat) (0 : Nat) rfl (mixedGodAt (O := Bool)).1,primary,live,finite⟩

/-- The common model supports an A3 reconstruction of I.7 and a
    scoped II.10 via I.11. The latter uses presence of the same
    God in the actual intrinsic domain, not mere global existence. -/
theorem compositeI07II10DistinctExistenceCoordinates :
    featureConceptualEdgeBase.SelfCause (0 : Nat) ∧
    ¬ featureConceptualEdgeEpisode.EssentialByDoubleDependence (0 : Nat) (3 : Nat) ∧
    featureConceptualEdgeBase.Exists (3 : Nat) ∧
    ¬ featureConceptualEdgeEpisode.intrinsicExists true (3 : Nat) := by
  have god := mixedGodAt (O := Bool)
  have self := EthicaPartI.Extended.I07FromObtaining featureExtendedI (0 : Nat) god.1
    featureConceptualEdgeBase.actualCase trivial
  have distinct := EthicaPartII.Extended.II10ForGodFromAbsenceCaseAgreement
    featureExtendedI featureJointThroughII.II (3 : Nat) (0 : Nat) rfl god (fun w _ _ =>
      ⟨featureConceptualEdgeBase.actualCase,featureExtendedI.property.b13ActualCaseAdmissible,
        fun _ => .inr (by decide : (0 : Nat) ≠ 3)⟩)
  exact ⟨self,distinct,trivial,by change ¬ (true = false ∨ (3 : Nat) ≠ 3); simp⟩

theorem compositeII10SeparateIntrinsicCaseTest :
    EthicaPure.Audit.ii10Core.I.val.I07Statement ∧
    EthicaPure.Audit.ii10Core.I.val.ExistsNecessarily (0 : Nat) ∧
    EthicaPure.Audit.ii10Core.N.intrinsicCaseAdmissible true ∧
    ¬ EthicaPure.Audit.ii10Core.N.intrinsicExists true (0 : Nat) ∧
    EthicaPure.Audit.ii10Core.N.EssentialByDoubleDependence (0 : Nat) (3 : Nat) :=
  EthicaPure.Audit.ii10IntrinsicGapEvenWithI11

/-- An actual operation starts the entire formal-mode chain.
The chain on its own does not label each predecessor as the
cause of its represented object. -/
theorem compositeActualII09FormalChain :
    ∃ seq : Nat → OperativeIdeaState featureConceptualEdgeEpisode featureConceptualEdgeBase.actualCase,
      (seq 0).val = (Sum.inl 8,false) ∧
      ∀ k, FormalIdeaPredecessor featureConceptualEdgeEpisode featureConceptualEdgeBase.actualCase
        (seq (k+1)) (seq k) := by
  obtain ⟨root,whole,nec,_⟩ := featureJointII03
  have hc := featureExtendedI.property.b13ActualCaseAdmissible
  obtain ⟨i,rep,act,determinate⟩ :=
    featureJointOccurrences.b09cComprehensiveIdeaCoversFormallyOperatingOccurrence
      (0 : Nat) root (4 : Nat) false (Sum.inl 4) (mixedGodAt (O := Bool)) whole
      (nec _ hc) rfl (taggedFinite 4 (by decide)) rfl
  have same := rep.1
  subst i
  let z : OperativeIdeaState featureConceptualEdgeEpisode featureConceptualEdgeBase.actualCase :=
    ⟨(Sum.inl 8,false),act,determinate⟩
  obtain ⟨seq,initial,edges⟩ := EthicaPartII.Extended.II09FormalModeChain
    featureExtendedI featureJointThroughII.II featureJointFiniteIdeas _ hc z
  exact ⟨seq,congrArg Subtype.val initial,edges⟩

theorem compositeActualII09SameIdeaHasThoughtCauseAndFormalChain :
    (∃ a, featureConceptualEdgeBase.thoughtAttribute a ∧ featureJointThroughII.explanation.explains
      (0 : Nat) (.asAttribute a) (featureConceptualEdgeEpisode.ideaMode (Sum.inl 8))) ∧
    ∃ seq : Nat → OperativeIdeaState featureConceptualEdgeEpisode featureConceptualEdgeBase.actualCase,
      (seq 0).val = (Sum.inl 8,false) ∧
      ∀ k, FormalIdeaPredecessor featureConceptualEdgeEpisode featureConceptualEdgeBase.actualCase
        (seq (k+1)) (seq k) := by
  obtain ⟨a,ta,source,_,_⟩ := featureJointThroughII.II05 (0 : Nat) (Sum.inl 8)
    (mixedGodAt (O := Bool)) trivial
  exact ⟨⟨a,ta,source⟩,compositeActualII09FormalChain⟩

theorem compositeActualII20ReflectsPrimaryFormalMode :
    featureConceptualEdgeBase.ideatum (Sum.inl 223) = .existence
      (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4)) ∧
    featureConceptualEdgeBase.InGod (0 : Nat) (featureConceptualEdgeEpisode.ideaMode (Sum.inl 223)) ∧
    (∃ p, featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode p)
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 223)))) ∧
    (Sum.inl 223 : IdeaCoordinate) ≠ Sum.inl 4 := by
  obtain ⟨i,a,tag,live,inhere,ta,first,second,chain⟩ := compositeC.II20ForChosenBody compositeReflection
    (3 : Nat) (0 : Nat) (4 : Nat) (Sum.inl 4) rfl (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩ rfl (taggedFinite 4 (by decide))
  have same := existenceTag i 223 tag
  subst i
  exact ⟨tag,inhere,chain,fun eq => (by decide : (223 : Nat) ≠ 4) (Sum.inl.inj eq)⟩

theorem compositeActualII38IndependentCommonFeatureAccess :
    CommonInFamily featureConceptualEdgeEpisode compositeCommon featureConceptualEdgeEpisode.Body (4 : Nat) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4) := by
  have seen := compositeActualII45ToII47DivineAspect.2.2.2.1
  have adeq := compositeC.II38ForAnyCommonFeature compositeAffectionLayer compositeCommonLayer
    (4 : Nat) (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
    compositeSharedBodyFeature (by
      intro b _ own
      have b4 := own.2
      subst b
      have together : compositeMotion.jointlyDeterminesEffect (4 : Nat) (108 : Nat) false :=
        ⟨rfl,.inl ⟨rfl,rfl⟩⟩
      exact ⟨(108 : Nat),false,compositeBodyAt 108 (by decide) rfl,together,⟨together,rfl⟩⟩)
    (Sum.inr 4) ⟨rfl,rfl,rfl⟩ seen
  exact ⟨compositeSharedBodyFeature,seen,adeq⟩

/-- The old III.19/20 bridge is too strong on the mixed-image case.
An orientation toward 108 neither supplies an aid to the subject's
actual body nor introduces an impediment in the current exercise
relation. The passage to imagined preservation is a separate issue. -/
theorem compositeIII19III20OrientationNotBodilyExercise :
    featureConceptualEdgeEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .sadness ∧
    ¬ compositeAffect.supportsExercise (108 : Nat) (4 : Nat) ∧
    ¬ compositeAffect.impedesExercise (108 : Nat) (4 : Nat) :=
  ⟨compositeOperation108.own,compositeActualIII17SameObjectOpposedOrientations.1,
    compositeActualIII17SameObjectOpposedOrientations.2.1,
    by change ¬ (108 : Nat) = 5; decide,fun absurd => absurd⟩

/-- This gives the positive ingredient for III.19 in the current
carrier: toward the present image and persistent while the object is
absent and does not itself support bodily exercise. It is not the
full inference from an imagined fate to its new felt affect. -/
theorem compositeIII19LovedAbsentImageStillSupportsEffort :
    compositeFavorableImageEffort (3 : Nat) (4 : Nat) (108 : Nat) false true ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (108 : Nat) ∧
    ¬ compositeAffect.supportsExercise (108 : Nat) (4 : Nat) := by
  exact ⟨⟨compositeOperation108,compositeThroughIIIPersistence.III06 (3 : Nat)
    (taggedFinite 3 (by decide)),compositeActualIII17SameObjectOpposedOrientations.1⟩,
    compositeActualDelayedTraceAndAssociation.2.2.1,compositeIII19III20OrientationNotBodilyExercise.2.2.2.1⟩

/-- The older image-effort interface as a whole is not satisfiable
here, regardless of the assignment of comparative powers. Its
identification of this idea's existence-target 8 as the same
bodily modification of body 4 would require 8 = 5. The revised
III.19/20 proof calls the relevant presentation fields directly
instead of appealing to that identification. -/
theorem compositeOldImageEffortIdentityImpossible
    (P : EthicaClosed.ThroughIIIEmbodied.QualitativeParallelPower compositeEmbodied) :
    ¬ Nonempty (EthicaClosed.ThroughIIIEmbodied.QualitativeImageEffort
      compositeEmbodied compositeAffectionLayer P) := by
  rintro ⟨effort⟩
  obtain ⟨m,tag,_,modification,_,_,_⟩ := effort.imageStaysWithSameModification
    (3 : Nat) (4 : Nat) (108 : Nat) false (Sum.inl 8) true
    compositeOperation108.own compositeOperation108.bodily
    compositeOperation108.represents compositeOperation108.presented
  have m8 : m = (8 : Nat) := (EthicaTarget.existence.inj tag).symm
  exact (by decide : (8 : Nat) ≠ 5) (m8.symm.trans modification)

/-- The comparison here is at the presented operation, not a
global identification of existence-ideatum and bodily modification. -/
def compositePresentedPower : EthicaClosed.ThroughIIIEmbodied.QualitativeParallelPower compositeEmbodied where
  bodyIncreases _ s t := s = false ∧ t = true
  thinkingIncreases h s t := h = (3 : Nat) ∧ s = false ∧ t = true
  supportsThinking _ h := h = (3 : Nat)
  restrictsThinking i h := i = (Sum.inl 8 : IdeaCoordinate) ∧ h = (3 : Nat)
  alignedModificationPreservesDirection _ _ _ _ _ own _ _ _ _ _ :=
    ⟨fun _ _ change => ⟨own.1,change⟩,fun _ => own.1,False.elim⟩

def compositeSeekingAbsentAlternative (h d : Nat) (t : Bool) : Prop :=
  d = 7 ∧ compositeConatus.tendsToPersist h ∧
    ∃ e i, compositeImagination.presentsAsHere h e i t ∧ compositePresentedPower.restrictsThinking i h

def compositePresentedEffort :
    EthicaClosed.ThroughIIIEmbodied.PresentedImageEffort compositeEmbodied compositeAffectionLayer compositePresentedPower where
  tendsTowardImage h e t :=
    compositeConatus.tendsToPersist h ∧ ∃ i, compositeImagination.presentsAsHere h e i t
  seeksCounterimage := compositeSeekingAbsentAlternative
  contraryPresentation d e := d = (7 : Nat) ∧ (e = (108 : Nat) ∨ e = (120 : Nat))
  avoidsImage h e t := ∃ d, d = (7 : Nat) ∧ (e = (108 : Nat) ∨ e = (120 : Nat)) ∧ compositeSeekingAbsentAlternative h d t
  favorablePresentationExercisesEffort _ _ i _ _ persistence _ presents _ :=
    ⟨persistence,i,presents⟩
  harmfulPresentationAdmitsCounterimage := by
    intro h e i s t _ here _
    obtain ⟨b,o,_,joint,_,_,_,_⟩ := here
    exact ⟨(7 : Nat),rfl,joint.2.elim (fun left => .inl left.1) (fun right => .inr right.1)⟩
  counterimageWouldBlockPresentation := by
    intro h d e t contra img
    change ImaginesAt compositeParts compositeImagination h d t at img
    obtain ⟨z,_,here⟩ := img
    obtain ⟨_,_,_,joint,_,_,_,_⟩ := here
    exact joint.2.elim (fun q => (by decide : (7 : Nat) ≠ 108) (contra.1.symm.trans q.1))
      (fun q => (by decide : (7 : Nat) ≠ 120) (contra.1.symm.trans q.1))
  harmfulPresentationExercisesEffort := by
    intro h d e i s t persistence _ here loss contra _
    obtain ⟨b,o,own,joint,live,rep,seen,scope⟩ := here
    exact ⟨contra.1,persistence,e,i,⟨b,o,own,joint,live,rep,seen,scope⟩,rep.1,own.1⟩
  seekingExclusionCountsAsAvoidance _ d _ _ contra effort := ⟨d,contra.1,contra.2,effort⟩

/-- One imagined loss, without fixing the observer's response. The
presentation of 108 does not assert that a destruction occurred. -/
def compositeImaginesLoss (h e : Nat) (t : Bool) : Prop :=
  e = 108 ∧ h = 3 ∧ t = true ∧ compositeImagination.presentsAsHere h e (Sum.inl 8) t

def compositePresentedFates :
    EthicaClosed.ThroughIIIEmbodied.PresentedFateLaws compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositePresentedPower compositePresentedEffort where
  preservedImage stance h e x t := e = (108 : Nat) ∧
    (match stance with | .protect => x = (51 : Nat) | .exclude => x = (52 : Nat)) ∧
    compositeExperienced h x t
  destroyedImage stance h e x t := compositeImaginesLoss h e t ∧
    (match stance with | .protect => x = (52 : Nat) | .exclude => x = (51 : Nat)) ∧
    compositeExperienced h x t
  aidsEffort h e x t := e = (108 : Nat) ∧ x = (51 : Nat) ∧ compositeExperienced h x t
  hindersEffort h e x t := e = (108 : Nat) ∧ x = (52 : Nat) ∧ compositeExperienced h x t
  b19LovedImageSupportsThinking := by
    intro h e i t _ here _
    obtain ⟨_,_,own,_,_,_,_,_⟩ := here
    exact own.1
  b19PreservingImageSupportsTendency _ _ _ _ _ preserves := preserves
  b19DestructiveImageOpposesTendency _ _ _ _ _ loss := ⟨loss.1.1,loss.2.1,loss.2.2⟩
  b20HatedImageRestrictsThinking := by
    intro h e i t _ here _
    obtain ⟨_,_,own,_,_,rep,_,_⟩ := here
    exact ⟨rep.1,own.1⟩
  b20DestructiveImageSupportsExclusion _ _ _ _ _ _ _ loss := ⟨loss.1.1,loss.2.1,loss.2.2⟩
  b19AidClassifiesAsJoy h _ x t preserves := by
    refine ⟨preserves.2.2, ?_⟩
    change compositeContribution h x t = .joy
    rw [preserves.2.1]
    rfl
  b19ImpedimentClassifiesAsSadness h _ x t loss := by
    refine ⟨loss.2.2, ?_⟩
    change compositeContribution h x t = .sadness
    rw [loss.2.1]
    rfl

theorem compositeActualIII19PreservationOnly :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    ¬ compositeAffect.supportsExercise (108 : Nat) (4 : Nat) := by
  have h := compositeOperation108
  have toward := compositeEmbodied.III19Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (51 : Nat) false true rfl (taggedFinite 3 (by decide))
    (mixedGodAt (O := Bool)) h.own (compositeBodyAt 108 (by decide) rfl) h.bodily (fun bad => bad)
    compositeActualIII17SameObjectOpposedOrientations.1
  exact ⟨toward.1 ⟨rfl,rfl,compositeActualIII14III15RecalledJoy.1⟩,
    compositeIII19III20OrientationNotBodilyExercise.2.2.2.1⟩

/-- If the same imagined destruction yields the same affect token
in both routes, the simultaneous orientations from III.17 make
19's sadness and 20's joy inconsistent. One must index the relevant
fate by an orientation, use two affect tokens, or restrict the reading. -/
theorem compositeIII19III20NoSameDestructionAffect
    (V : EthicaClosed.ThroughIIIEmbodied.PresentedFateLaws compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositePresentedPower compositePresentedEffort) :
    ¬ ∃ x, V.destroyedImage .protect (3 : Nat) (108 : Nat) x true ∧
      V.destroyedImage .exclude (3 : Nat) (108 : Nat) x true := by
  rintro ⟨x,asLoss,asRelease⟩
  have h := compositeOperation108
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have both := compositeActualIII17SameObjectOpposedOrientations
  have sad := (compositeEmbodied.III19Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort V
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) x false true rfl (taggedFinite 3 (by decide))
    hg h.own (compositeBodyAt 108 (by decide) rfl) h.bodily (fun bad => bad) both.1).2 asLoss
  have joyful := compositeEmbodied.III20Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort V
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) x false true rfl (taggedFinite 3 (by decide))
    hg h.own (compositeBodyAt 108 (by decide) rfl) h.bodily (fun bad => bad) both.2.1 asRelease
  exact EthicaClosed.ThroughIIIEmbodied.Direction.noConfusion (sad.2.symm.trans joyful.2)

/-- Same subject, target, image, bodily operation and time; two
distinct responses to the same imagined loss through two attitudes. -/
theorem compositeActualIII19III20OneImageTwoResponseTokens :
    compositeImaginesLoss (3 : Nat) (108 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧ (52 : Nat) ≠ 51 := by
  have h := compositeOperation108
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have body := compositeBodyAt 108 (by decide) rfl
  have both := compositeActualIII17SameObjectOpposedOrientations
  have loss : compositeImaginesLoss 3 108 true := ⟨rfl,rfl,rfl,h.represents.1 ▸ h.presented⟩
  have feltSad : compositeExperienced 3 52 true := ⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩
  have sad := (compositeEmbodied.III19Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (52 : Nat) false true rfl (taggedFinite 3 (by decide))
    hg h.own body h.bodily (fun bad => bad) both.1).2 ⟨loss,rfl,feltSad⟩
  have joy := compositeEmbodied.III20Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (51 : Nat) false true rfl (taggedFinite 3 (by decide))
    hg h.own body h.bodily (fun bad => bad) both.2.1 ⟨loss,rfl,compositeActualIII14III15RecalledJoy.1⟩
  exact ⟨loss,sad,joy,by decide⟩

inductive CompositeViewpoint | now | nearFuture | farFuture | rememberedPast | essenceOnly
  deriving DecidableEq

def compositeViewRank : CompositeViewpoint → Nat
  | .now => 5 | .nearFuture => 4 | .farFuture => 3 | .rememberedPast => 2 | .essenceOnly => 1

def compositeViewEpisode (h e : Nat) (t : Bool) : Prop := h = 3 ∧ (e = 120 ∨ e = 108) ∧ t = true

/-- Old unindexed isolation is not assumed. In the positive
comparison the operation is selected before varying its viewpoints. -/
def compositeTemporalComparisonCore :
    EthicaClosed.ThroughIIIEmbodied.TemporalImageCore compositeEmbodied compositeAffectionLayer where
  dated _ _ _ _ := True
  isolated _ _ _ _ := False
  bodilyAspect _ _ := true
  affectOf _ _ _ := (51 : Nat)
  b18IsolatedAspectTracksSameOccurrence _ _ _ _ _ _ _ _ _ _ impossible := impossible.elim

def compositePerspectiveComparison :
    EthicaClosed.ThroughIIIEmbodied.ComparativeImageLaws compositeEmbodied compositeAffectionLayer
      compositeTemporalComparisonCore CompositeViewpoint where
  attends (h e : Nat) (i : IdeaCoordinate) (t : Bool) _ :=
    compositeViewEpisode h e t ∧ i = Sum.inl 8
  otherwiseComparable (h e : Nat) (i : IdeaCoordinate) (t : Bool) _ _ :=
    compositeViewEpisode h e t ∧ i = Sum.inl 8
  presentsNowIn (h e : Nat) (t : Bool) c := compositeViewEpisode h e t ∧ c = .now
  excludesNowIn (h e : Nat) (t : Bool) c := compositeViewEpisode h e t ∧ c ≠ .now
  lessExcluding _ _ _ a c := compositeViewRank c < compositeViewRank a
  strongerImage _ _ _ a c := compositeViewRank c < compositeViewRank a
  strongerAffect _ _ _ a c := 2 * compositeViewRank c < 2 * compositeViewRank a
  placedOnSide (h e : Nat) (t : Bool) a r := compositeViewEpisode h e t ∧
    match a with | .now => r = .present | .nearFuture | .farFuture => r = .future | .rememberedPast => r = .past | .essenceOnly => False
  imaginedAsNearer _ _ _ a c := a = .nearFuture ∧ c = .farFuture
  lessExclusionStrengthensSameImage _ _ _ _ _ _ _ _ _ _ ord := ord
  imageStrengthTransfersToAffect _ _ _ _ _ _ _ _ _ _ _ ord := Nat.mul_lt_mul_of_pos_left ord (by decide)
  presentComparedToExclusion := by
    intro h e t a c recent absent
    have eq := recent.2
    subst a
    cases c <;> first | exact (absent.2 rfl).elim | decide
  timeSideSuppliesExclusion := by
    intro h e i t a c r side positive negative _
    have an : a = .now := by
      cases a <;> first | rfl | cases positive.2
    have cn : c ≠ .now := by
      intro eq
      subst c
      rcases side with tag | tag
      · have wrong := negative.2
        rw [tag] at wrong
        cases wrong
      · have wrong := negative.2
        rw [tag] at wrong
        cases wrong
    exact ⟨⟨positive.1,an⟩,⟨negative.1,cn⟩⟩
  nearOnSameSideLessExcluding := by
    intro h e t a c r _ _ _ near
    have ha := near.1
    have hc := near.2
    subst a; subst c
    decide

def compositeEpistemicModalVocabulary : EthicaPartIV.Vocabulary compositeAffect :=
  { compositeEthicalVocabulary with
    byEssenceEntailsExistence := fun x => x = (0 : Nat)
    byEssenceExcludesExistence := fun _ => False }

def compositeModalViewpointLaws :
    EthicaClosed.ThroughIIIEmbodied.ModalComparisonLaws compositeEmbodied compositeAffectionLayer
      compositeTemporalComparisonCore compositePerspectiveComparison compositeEpistemicModalVocabulary where
  imaginedNecessary (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ a = .now
  imaginedNonnecessary (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ a ≠ .now
  imaginedPossibleFuture (h e : Nat) (t : Bool) a :=
    compositeViewEpisode h e t ∧ (a = .nearFuture ∨ a = .farFuture)
  imaginedContingent (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ a = .essenceOnly
  knowsNotNow (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ a ≠ .now
  supportsExistenceByImage _ _ _ a := a = .nearFuture ∨ a = .farFuture ∨ a = .rememberedPast
  necessaryViewAffirmsNow _ _ _ _ h := h
  nonnecessaryViewExcludesInComparison _ _ _ _ h := h
  futureSupportWithUndecidedCauses _ _ _ _ _ h := h.2.elim Or.inl (fun e => .inr (.inl e))
  noSupportWithUndecidedEssence := by
    intro h e t c _ atEssence support
    have same := atEssence.2
    subst c
    rcases support with h | h | h <;> cases h
  supportLessExcludingWithSharedAbsence := by
    intro h e t a c _ absC support lacks
    have cOnly : c = .essenceOnly := by
      cases c
      · exact (absC.2 rfl).elim
      · exact (lacks (.inl rfl)).elim
      · exact (lacks (.inr (.inl rfl))).elim
      · exact (lacks (.inr (.inr rfl))).elim
      · rfl
    subst c
    change compositeViewRank CompositeViewpoint.essenceOnly < compositeViewRank a
    rcases support with yes | yes | yes <;> subst a <;> decide
  strictAffectComparisonComposes _ _ _ _ _ _ h j := Nat.lt_trans j h

def compositeComparisonAnchor :
    EthicaClosed.ThroughIIIEmbodied.CommonImageComparison compositeEmbodied compositeAffectionLayer
      (3 : Nat) (4 : Nat) (120 : Nat) true (Sum.inl 8) true :=
  ⟨compositeOperation120.represents,compositeOperation120.presented⟩

theorem compositeComparisonAttends (a c : CompositeViewpoint) :
    EthicaClosed.ThroughIIIEmbodied.ComparablePair compositeEmbodied compositeAffectionLayer
      compositeTemporalComparisonCore compositePerspectiveComparison compositeComparisonAnchor a c :=
  ⟨⟨⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩,⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩⟩,⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩⟩

theorem compositeActualIV09IV10ViewpointComparisons :
    compositePerspectiveComparison.strongerAffect (3 : Nat) (Sum.inl 8) true .now .nearFuture ∧
    compositePerspectiveComparison.strongerAffect (3 : Nat) (Sum.inl 8) true .nearFuture .farFuture := by
  let first := compositeComparisonAttends .now .nearFuture
  let next := compositeComparisonAttends .nearFuture .farFuture
  have less := compositePerspectiveComparison.presentComparedToExclusion (3 : Nat) (120 : Nat) true .now .nearFuture
    ⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩ ⟨⟨rfl,.inl rfl,rfl⟩,CompositeViewpoint.noConfusion⟩
  have a := compositeEmbodied.IV09Compare compositeAffectionLayer compositeTemporalComparisonCore
    compositePerspectiveComparison (3 : Nat) (4 : Nat) (120 : Nat) true (Sum.inl 8) true .now .nearFuture
    compositeComparisonAnchor.represented compositeComparisonAnchor.appearance first.1 first.2 less
  have b := compositeEmbodied.IV10 compositeAffectionLayer compositeTemporalComparisonCore
    compositePerspectiveComparison (3 : Nat) (4 : Nat) (120 : Nat) true (Sum.inl 8) true .nearFuture .farFuture
    .future compositeComparisonAnchor.represented compositeComparisonAnchor.appearance next.1 next.2 (.inr rfl)
    ⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩ ⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩ ⟨rfl,rfl⟩
  exact ⟨a.2,b.2⟩

/-- Both future readings know the object is not now present.
Only the possible reading supplies support in this comparison.
This is a specified reading of essence, not truth of a modal
claim about all worlds, and not proof the event will occur. -/
theorem compositeActualIV11IV12FourViewpoints :
    compositePerspectiveComparison.strongerAffect (3 : Nat) (Sum.inl 8) true .now .farFuture ∧
    compositePerspectiveComparison.strongerAffect (3 : Nat) (Sum.inl 8) true .farFuture .essenceOnly ∧
    compositeModalViewpointLaws.knowsNotNow (3 : Nat) (120 : Nat) true .farFuture ∧
    compositeModalViewpointLaws.knowsNotNow (3 : Nat) (120 : Nat) true .essenceOnly ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (120 : Nat) := by
  have possible : compositeEpistemicModalVocabulary.PossibleByCauses (120 : Nat) :=
    ⟨taggedFinite 120 (by decide),fun absent => absent⟩
  have contingent : compositeEpistemicModalVocabulary.ContingentByEssence (120 : Nat) :=
    ⟨taggedFinite 120 (by decide),by change (120 : Nat) ≠ 0; decide,fun absent => absent⟩
  have laterAbsent := (show compositeModalViewpointLaws.knowsNotNow (3 : Nat) (120 : Nat) true .farFuture
    from ⟨⟨rfl,.inl rfl,rfl⟩,CompositeViewpoint.noConfusion⟩)
  have essenceAbsent := (show compositeModalViewpointLaws.knowsNotNow (3 : Nat) (120 : Nat) true .essenceOnly
    from ⟨⟨rfl,.inl rfl,rfl⟩,CompositeViewpoint.noConfusion⟩)
  have first := EthicaClosed.ThroughIIIEmbodied.IV11 compositeEmbodied compositeAffectionLayer
    compositeTemporalComparisonCore compositePerspectiveComparison compositeEpistemicModalVocabulary
    compositeModalViewpointLaws compositeComparisonAnchor .now .farFuture (compositeComparisonAttends _ _)
    ⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩ ⟨⟨rfl,.inl rfl,rfl⟩,CompositeViewpoint.noConfusion⟩
  have second := EthicaClosed.ThroughIIIEmbodied.IV12 compositeEmbodied compositeAffectionLayer
    compositeTemporalComparisonCore compositePerspectiveComparison compositeEpistemicModalVocabulary
    compositeModalViewpointLaws compositeComparisonAnchor .farFuture .essenceOnly (compositeComparisonAttends _ _)
    possible contingent ⟨⟨rfl,.inl rfl,rfl⟩,.inr rfl⟩ ⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩ laterAbsent essenceAbsent
  exact ⟨first,second,laterAbsent,essenceAbsent,compositeActualIII11OperationDirection.2.2.2⟩

/-- A four-step comparison is about views in the same world, not
four possible worlds or four bodily operations. -/
theorem compositeActualIV12cSameEpisodeAcrossFourViews :
    compositePerspectiveComparison.strongerAffect (3 : Nat) (Sum.inl 8) true .now .essenceOnly := by
  have possible : compositeEpistemicModalVocabulary.PossibleByCauses (120 : Nat) :=
    ⟨taggedFinite 120 (by decide),fun absent => absent⟩
  have contingent : compositeEpistemicModalVocabulary.ContingentByEssence (120 : Nat) :=
    ⟨taggedFinite 120 (by decide),by change (120 : Nat) ≠ 0; decide,fun absent => absent⟩
  exact EthicaClosed.ThroughIIIEmbodied.IV12c compositeEmbodied compositeAffectionLayer
    compositeTemporalComparisonCore compositePerspectiveComparison compositeEpistemicModalVocabulary
    compositeModalViewpointLaws compositeComparisonAnchor .now .nearFuture .farFuture .essenceOnly
    (compositeComparisonAttends _ _) (compositeComparisonAttends _ _) (compositeComparisonAttends _ _)
    ⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩ ⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩ ⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩ rfl ⟨rfl,rfl⟩
    possible contingent ⟨⟨rfl,.inl rfl,rfl⟩,.inr rfl⟩ ⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩
    ⟨⟨rfl,.inl rfl,rfl⟩,CompositeViewpoint.noConfusion⟩ ⟨⟨rfl,.inl rfl,rfl⟩,CompositeViewpoint.noConfusion⟩

theorem compositeActualAbsenceDoesNotGiveMetaphysicalContingency :
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (120 : Nat) ∧
    ¬ compositeEthicalVocabulary.ContingentByEssence (120 : Nat) := by
  exact ⟨compositeActualIII11OperationDirection.2.2.2,
    fun contingent => contingent.2.1 (fun _ _ => trivial)⟩

/-- The strength ordering of the view does not by itself constrain
the affect measure. The second branch is the flat negative control,
not a model satisfying the positive transfer bridge. -/
def compositeViewResponse (coupled : Bool) (v : CompositeViewpoint) : Nat :=
  if coupled then 2 * compositeViewRank v else 2

theorem compositeIV09ImageAndAffectOrdersIndependent :
    compositePerspectiveComparison.strongerImage (3 : Nat) (Sum.inl 8) true .now .nearFuture ∧
    compositeViewResponse true .nearFuture < compositeViewResponse true .now ∧
    ¬ compositeViewResponse false .nearFuture < compositeViewResponse false .now :=
  ⟨by change (4 : Nat) < 5; decide,by decide,by decide⟩

def compositeRememberedViewpointLaws :
    EthicaClosed.ThroughIIIEmbodied.RememberedComparisonLaws compositeEmbodied compositeAffectionLayer
      compositeTemporalComparisonCore compositePerspectiveComparison compositeEpistemicModalVocabulary
      compositeModalViewpointLaws where
  remembersAsPast (h e : Nat) (t : Bool) a :=
    h = 3 ∧ e = 108 ∧ t = true ∧ a = .rememberedPast
  rememberedPastSupportsExistence _ _ _ _ _ past _ _ := .inr (.inr past.2.2.2)

/-- The replay of cue 120 supplies the recollection of 108; 108 remains
absent. The comparison is between two readings of the resulting image,
not between 120 and 108 or between actual presence and absence. -/
theorem compositeActualIV13RecalledPastAndContingency :
    ∃ o i, compositeEmbodied.N.occurrenceRepresentedBy i (4 : Nat) o ∧
      compositeImagination.remembersAt (3 : Nat) (108 : Nat) true ∧
      compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) i true ∧
      compositePerspectiveComparison.strongerAffect (3 : Nat) i true .rememberedPast .essenceOnly ∧
      ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (108 : Nat) := by
  have learns : LearnedTogether compositeParts compositeImagination (4 : Nat) (120 : Nat) (108 : Nat) :=
    ⟨false,true,false,⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩,
      ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩⟩
  have contingent : compositeEpistemicModalVocabulary.ContingentByEssence (108 : Nat) :=
    ⟨taggedFinite 108 (by decide),by change (108 : Nat) ≠ 0; decide,fun absent => absent⟩
  obtain ⟨o,i,rep,recall,here,strength⟩ :=
    EthicaClosed.ThroughIIIEmbodied.IV13 compositeEmbodied compositeAffectionLayer
      compositeTemporalComparisonCore compositePerspectiveComparison compositeEpistemicModalVocabulary
      compositeModalViewpointLaws compositeRememberedViewpointLaws compositeAssociation
      (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) (108 : Nat) true .rememberedPast .essenceOnly
      rfl trivial (mixedGodAt (O := Bool)) compositeOperation108.own
      (compositeBodyAt 108 (by decide) rfl) (by change (108 : Nat) ≠ 120; decide) learns ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      (fun blocked => blocked) ⟨rfl,rfl,rfl,rfl⟩ contingent ⟨⟨rfl,.inr rfl,rfl⟩,rfl⟩
      ⟨⟨rfl,.inr rfl,rfl⟩,CompositeViewpoint.noConfusion⟩
      ⟨⟨rfl,.inr rfl,rfl⟩,CompositeViewpoint.noConfusion⟩
  have att := (show compositeViewEpisode (3 : Nat) (108 : Nat) true ∧ i = Sum.inl 8
    from ⟨⟨rfl,.inr rfl,rfl⟩,rep.1⟩)
  exact ⟨o,i,rep,recall,here,strength ⟨att,att⟩ att,
    compositeActualDelayedTraceAndAssociation.2.2.1⟩

/-- Although the IV.9/10 and IV.8 configurations use the same body,
    operation and time, their object positions cannot be identified:
    IV.8's concern in this operation is body 4, not image target 120. -/
theorem compositeIV16IV17CurrentImageNotYetConsciousEvaluation
    (block warrant : Prop) :
    compositePerspectiveComparison.strongerAffect (3 : Nat) (Sum.inl 8) true .now .nearFuture ∧
    (compositeScopedConsciousEvaluation block warrant).concerns (3 : Nat) (4 : Nat) (4 : Nat) true ∧
    ¬ (compositeScopedConsciousEvaluation block warrant).concerns (3 : Nat) (120 : Nat) (4 : Nat) true := by
  refine ⟨compositeActualIV09IV10ViewpointComparisons.1,⟨⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩,?_⟩
  rintro ⟨_, present | wrong⟩
  · exact (by decide : (120 : Nat) ≠ 4) present.2
  · exact Bool.noConfusion wrong.1

/-- In the current shared example, the joy restored by association
    is not yet supplied with any efficient source in the affect layer.
    Its cue must not be substituted for such a source in IV.18. -/
theorem compositeIV18RecalledJoyDoesNotSupplyEfficientSource :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ ∃ c, compositeAffectiveRecall.efficientSource c (51 : Nat) := by
  have opposite := compositeActualIII19III20OneImageTwoResponseTokens
  refine ⟨opposite.2.2.1,opposite.2.1,?_⟩
  rintro ⟨c, source⟩
  change (c = (120 : Nat) ∧ (51 : Nat) = 50) ∨ (c = (108 : Nat) ∧ (51 : Nat) = 52) at source
  rcases source with origin | origin <;> omega

/-- II.7 has a genuine existence-order example here, but its first
    idea is not accessed by this mind. Two actual operations likewise
    need not furnish two different perceived idea tokens. -/
theorem compositeV01NotAnOrderOfTwoContemplatedOperations :
    featureConceptualEdgeEpisode.ideaConnection (Sum.inl 4) (Sum.inl 8) ∧
    ¬ featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 4) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    (∀ i j : IdeaCoordinate, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) false →
      featureConceptualEdgeEpisode.occurrenceRepresentedBy j (4 : Nat) true → i = j) :=
  ⟨compositeActualII07AlignedExistenceTargets.2.1,compositeActualII22ProperReflection.2.2.1,
    compositeOperation108.accessible,fun _ _ left right => left.1.trans right.1.symm⟩

def compositeConsideredCause :
    EthicaClosed.ThroughIIIEmbodied.AttentionalDetachment compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall where
  entertainsExternalAttribution (h s e : Nat) (t : Bool) :=
    compositeAffectiveRecall.attributesExternally h s e t ∧ t = false
  reconnectsWithOtherThought (h e : Nat) (i : IdeaCoordinate) (t : Bool) :=
    e = 51 ∧ i = Sum.inr 4 ∧ t = true ∧ featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i
  vacillatesThroughConsideredCause (h s e : Nat) (t : Bool) :=
    compositeAffectiveRecall.attributesExternally h s e t ∧ t = false
  consideredOriginHasAttribution _ _ _ _ h := h.1
  thisVacillationRequiresConsideredCause _ _ _ _ h := h

/-- The old source attribution is still available; it receives no
    current attention. The same joy need not disappear. -/
theorem compositeActualV02DetachedAttentionKeepsJoy :
    compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) (51 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    compositeConsideredCause.reconnectsWithOtherThought (3 : Nat) (51 : Nat) (Sum.inr 4) true ∧
    ¬ compositeConsideredCause.vacillatesThroughConsideredCause (3 : Nat) (120 : Nat) (51 : Nat) true := by
  have prior : compositeConsideredCause.entertainsExternalAttribution (3 : Nat) (120 : Nat) (51 : Nat) false :=
    ⟨.inl ⟨.inl rfl,rfl,rfl,.inr (.inl ⟨rfl,.inl rfl⟩)⟩,rfl⟩
  have renewed := EthicaClosed.ThroughIIIEmbodied.V02ConsideredCause compositeEmbodied
    compositeAffectionLayer compositeAffectiveRecall compositeAttribution compositeConsideredCause
    (3 : Nat) (120 : Nat) (51 : Nat) (Sum.inr 4) false true
    (.inl rfl) (by change false ≠ true; decide) prior (fun attached => Bool.noConfusion attached.2)
    ⟨rfl,rfl,rfl,compositeActualII38IndependentCommonFeatureAccess.2.1⟩
  exact ⟨.inl compositeActualIII14III15RecalledJoy.2.1,
    compositeActualIII19III20OneImageTwoResponseTokens.2.2.1,renewed.2.2.2.1,renewed.2.2.2.2.2.2⟩

/-- The shared feature is projected from each of two actual operations.
    The adequate result does not turn their numerically shared percept
    into an adequate explanation of the whole modification. -/
theorem compositeActualV04SharedAspectOfBothOperations :
    (∀ o : Bool, ∃ i q, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) o ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧
      compositeNotion.isIdeaOfFeature q (4 : Nat) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) q ∧
      featureConceptualEdgeEpisode.AdequateIdea q ∧ i ≠ q ∧ ¬ featureConceptualEdgeEpisode.AdequateIdea i) := by
  intro o
  let e : Nat := if o then 120 else 108
  have external : featureConceptualEdgeEpisode.Body e := by
    cases o
    · exact compositeBodyAt 108 (by decide) rfl
    · exact compositeBodyAt 120 (by decide) rfl
  have jointly : compositeMotion.jointlyDeterminesEffect (4 : Nat) e o := by
    cases o
    · exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨i,q,rep,seen,notion,access,adequate⟩ :=
    compositeC.V04AtRecognizedChange compositeAffectionLayer compositeCommonLayer
      (0 : Nat) (3 : Nat) (4 : Nat) e (4 : Nat) o (mixedGodAt (O := Bool))
      rfl trivial ⟨rfl,rfl⟩ featureOwnBody external compositeSharedBodyFeature jointly ⟨jointly,rfl⟩
  exact ⟨i,q,rep,seen,notion,access,adequate,
    fun eq => Sum.noConfusion (rep.1.symm.trans (eq.trans notion.1)),
    fun all => (compositeAdequacyIffNotFragmentary i).mp all (.inr rep.1)⟩

inductive CompositeCausalReading | unexamined | necessary | possible | contingent
  deriving DecidableEq

def compositeCausalRank : CompositeCausalReading → Nat
  | .unexamined => 4 | .necessary => 3 | .possible => 2 | .contingent => 1

def compositeCausalImageLaws :
    EthicaClosed.ThroughIIIEmbodied.ComparativeImageLaws compositeEmbodied compositeAffectionLayer
      compositeTemporalComparisonCore CompositeCausalReading where
  attends (h e : Nat) (i : IdeaCoordinate) (t : Bool) _ := compositeViewEpisode h e t ∧ i = Sum.inl 8
  otherwiseComparable (h e : Nat) (i : IdeaCoordinate) (t : Bool) _ _ := compositeViewEpisode h e t ∧ i = Sum.inl 8
  presentsNowIn (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ a = .necessary
  excludesNowIn (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ (a = .possible ∨ a = .contingent)
  lessExcluding _ _ _ a c := compositeCausalRank c < compositeCausalRank a
  strongerImage _ _ _ a c := compositeCausalRank c < compositeCausalRank a
  strongerAffect _ _ _ a c := compositeCausalRank c < compositeCausalRank a
  placedOnSide (h e : Nat) (t : Bool) a ref :=
    compositeViewEpisode h e t ∧
      ((a = .necessary ∧ ref = .present) ∨ (a = .possible ∧ ref = .future))
  imaginedAsNearer _ _ _ _ _ := False
  lessExclusionStrengthensSameImage _ _ _ _ _ _ _ _ _ _ h := h
  imageStrengthTransfersToAffect _ _ _ _ _ _ _ _ _ _ _ h := h
  presentComparedToExclusion := by
    intro h e t a c now later
    have ha := now.2
    rcases later.2 with hc | hc <;> subst a <;> subst c <;> decide
  timeSideSuppliesExclusion := by
    intro h e i t a c ref directional now other _
    have ha := now.2.elim And.left (fun h => EthicaPartIII.TimeReference.noConfusion h.2)
    have notPresent : ref ≠ .present := by
      intro eq
      subst ref
      rcases directional with bad | bad <;> cases bad
    have hc := other.2.elim (fun h => (notPresent h.2).elim) And.left
    exact ⟨⟨now.1,ha⟩,⟨other.1,.inl hc⟩⟩
  nearOnSameSideLessExcluding _ _ _ _ _ _ _ _ _ bad := bad.elim

def compositeCausalModalLaws :
    EthicaClosed.ThroughIIIEmbodied.ModalComparisonLaws compositeEmbodied compositeAffectionLayer
      compositeTemporalComparisonCore compositeCausalImageLaws compositeEpistemicModalVocabulary where
  imaginedNecessary (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ a = .necessary
  imaginedNonnecessary (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ (a = .possible ∨ a = .contingent)
  imaginedPossibleFuture (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ a = .possible
  imaginedContingent (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ a = .contingent
  knowsNotNow (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ (a = .possible ∨ a = .contingent)
  supportsExistenceByImage _ _ _ a := a = .possible
  necessaryViewAffirmsNow _ _ _ _ h := h
  nonnecessaryViewExcludesInComparison _ _ _ _ h := h
  futureSupportWithUndecidedCauses _ _ _ _ _ h := h.2
  noSupportWithUndecidedEssence := by
    intro h e t a _ c p
    exact CompositeCausalReading.noConfusion (c.2.symm.trans p)
  supportLessExcludingWithSharedAbsence := by
    intro h e t a c _ nc support none
    have hc := nc.2.resolve_left none
    subst c
    subst a
    change (1 : Nat) < 2
    decide
  strictAffectComparisonComposes _ _ _ _ _ _ h k := Nat.lt_trans k h

def compositeCausalCharge : EthicaClosed.ThroughIIIEmbodied.AttributionOrder compositeEmbodied Nat where
  charge _ _ _ _ := 4
  toward _ _ _ _ n := n
  b48LowerChargeLowersTargetAffect _ _ _ _ _ _ lesser := lesser

def compositeImaginedCausalCharge :
    EthicaClosed.ThroughIIIEmbodied.ImaginedCausation compositeEmbodied Nat compositeCausalCharge where
  imaginedFree (h e _ : Nat) (t : Bool) := compositeViewEpisode h e t
  imaginedDetermined (h e _ : Nat) (t : Bool) := compositeViewEpisode h e t
  determinedCharge _ _ _ _ := 3
  b49OtherCausesDiminishCharge _ _ _ _ _ _ := by change (3 : Nat) < 4; decide

def compositeCompareCauses :
    EthicaClosed.ThroughIIIEmbodied.ComparedCausalImages compositeEmbodied compositeAffectionLayer
      compositeCausalCharge compositeImaginedCausalCharge compositeTemporalComparisonCore
      compositeCausalImageLaws compositeEpistemicModalVocabulary compositeCausalModalLaws where
  imaginesSimply (h e : Nat) _ (t : Bool) a := compositeViewEpisode h e t ∧ a = .unexamined
  awareOfADeterminingCause (h e : Nat) (t : Bool) a := compositeViewEpisode h e t ∧ a = .necessary
  simpleWithoutKnownCauseIsImaginedFree _ _ _ _ _ _ simple _ := simple.1
  necessaryViewGivesDeterminedAttribution _ _ _ _ _ taken := taken.1
  sameEpisodeComparisonTransfersToImage := by
    intro h e x i t a n simple necessary _ lower
    change compositeCausalRank n < compositeCausalRank a
    rw [simple.2,necessary.2]
    exact lower
  possibleViewIsNonnecessary _ _ _ _ h := ⟨h.1,.inl h.2⟩
  contingentViewIsNonnecessary _ _ _ _ h := ⟨h.1,.inr h.2⟩

theorem compositeActualV05SameJoyFourCausalReadings :
    compositeCausalImageLaws.strongerAffect (3 : Nat) (Sum.inl 8) true .unexamined .necessary ∧
    compositeCausalImageLaws.strongerAffect (3 : Nat) (Sum.inl 8) true .unexamined .possible ∧
    compositeCausalImageLaws.strongerAffect (3 : Nat) (Sum.inl 8) true .unexamined .contingent := by
  let att : compositeViewEpisode (3 : Nat) (120 : Nat) true ∧ (Sum.inl 8 : IdeaCoordinate) = Sum.inl 8 :=
    ⟨⟨rfl,.inl rfl,rfl⟩,rfl⟩
  exact (EthicaClosed.ThroughIIIEmbodied.V05 compositeEmbodied compositeAffectionLayer
    compositeAffectiveRecall compositeAttribution compositeCausalCharge compositeImaginedCausalCharge
    compositeTemporalComparisonCore compositeCausalImageLaws compositeEpistemicModalVocabulary compositeCausalModalLaws
    compositeCompareCauses (3 : Nat) (4 : Nat) (120 : Nat) (51 : Nat) true (Sum.inl 8) true .joy
    .unexamined .necessary .possible .contingent compositeComparisonAnchor
    compositeActualV02DetachedAttentionKeepsJoy.2.1 (.inl rfl) ⟨att.1,rfl⟩
    (fun never => CompositeCausalReading.noConfusion never.2) ⟨att.1,rfl⟩ ⟨att.1,rfl⟩ ⟨att.1,rfl⟩
    att ⟨⟨att,att⟩,att⟩ ⟨⟨att,att⟩,att⟩).2

/-- Identifying an operative causal chain is ontic; it need not
    make every contributor available to the perceiver of its effects. -/
theorem compositeActualV06ChainDoesNotCompleteThePercept :
    (∃ n : featureConceptualEdgeBase.FiniteOperativeState featureConceptualEdgeBase.actualCase,
      n.val.1 = (120 : Nat) ∧
      ∃ chain : Nat → featureConceptualEdgeBase.FiniteOperativeState featureConceptualEdgeBase.actualCase,
        chain 0 = n ∧ ∀ j, featureConceptualEdgeBase.FiniteOperativePredecessor
          featureConceptualEdgeBase.actualCase (chain (j+1)) (chain j)) ∧
    ∃ c : Nat, compositeHistory.requiredToExplain (120 : Nat) c ∧ ¬ compositeHistory.availableInIdea (Sum.inl 8) c := by
  let n : featureConceptualEdgeBase.FiniteOperativeState featureConceptualEdgeBase.actualCase :=
    ⟨((120 : Nat),true),taggedFinite 120 (by decide),trivial⟩
  have causal := EthicaPartI.Extended.I28 featureExtendedI
    featureConceptualEdgeBase.actualCase featureExtendedI.property.b13ActualCaseAdmissible n
  exact ⟨⟨n,rfl,causal⟩,compositeDatedOperationStillDoesNotGiveCompleteExternalExplanation
    (3 : Nat) (4 : Nat) (120 : Nat) (Sum.inl 8) true compositeOperation120.own compositeOperation120.presented⟩

theorem compositeActualV07AbsenceIsNotBlockedPresence :
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (108 : Nat) ∧
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) (Sum.inl 8) true ∧
    ¬ compositeImagination.blocksPresence (3 : Nat) (108 : Nat) true :=
  ⟨compositeActualDelayedTraceAndAssociation.2.2.1,compositeOperation108.presented,fun b => b⟩

/-- A pair of registered contributors to one bodily operation.
    These are not thereby efficient causes of the resulting recalled joy. -/
theorem compositeActualV08JointContributorsOfOneOperation :
    (∀ c : Nat, (c = 120 ∨ c = 108) →
      featureConceptualEdgeBase.causes c (.operation (4 : Nat) true) ∧
      compositeConatus.SameOperativeProfile c) ∧
    (120 : Nat) ≠ 108 := by
  refine ⟨?_,by decide⟩
  intro c co
  have finite : featureConceptualEdgeBase.FiniteDeterminate c := taggedFinite c (by omega)
  refine ⟨?_,(compositeThroughIIIPersistence.III07 c finite).1⟩
  rcases co with rfl | rfl
  · exact compositeActualIII02NoCrossDetermination.1
  · exact .inl (.inl (.inr ⟨by decide,rfl⟩))

/-- Holding one contributor's weight while adding a positive weight
    is not the same experiment as dividing a fixed total. -/
theorem compositeV08V09AdditionAndRedistributionDiffer :
    (4 : Nat) < 4 + 2 ∧ (4 : Nat) = 2 + 2 ∧ (2 : Nat) < 4 ∧
    (4 : Nat) = 4 + 0 ∧ ¬ (4 : Nat) < 4 := by decide

inductive CompositeAttentionView | broad | narrow
  deriving DecidableEq

def compositeAttentionCharge (v : CompositeAttentionView) (c : Nat) : Nat :=
  if c = 120 then (if v = .broad then 2 else 4)
  else if c = 108 ∧ v = .broad then 2 else 0

def compositeAttentionFocus (h x c : Nat) (t : Bool) (v : CompositeAttentionView) : Prop :=
  h = 3 ∧ x = 51 ∧ t = true ∧ (c = 120 ∨ (c = 108 ∧ v = .broad))

def compositeReducedDominance (h x : Nat) (t : Bool) (b n : CompositeAttentionView) : Prop :=
  h = 3 ∧ x = 51 ∧ t = true ∧ compositeAttentionCharge b 120 < compositeAttentionCharge n 120

def compositeAttentionLayer :
    EthicaClosed.ThroughIIIEmbodied.AttentionWithinAffect (Degree := Nat) compositeEmbodied CompositeAttentionView where
  total _ _ _ v := compositeAttentionCharge v 120 + compositeAttentionCharge v 108
  chargeIn _ _ c _ v := compositeAttentionCharge v c
  considers := compositeAttentionFocus
  restrictsLess := compositeReducedDominance
  harmsLess := compositeReducedDominance
  isLessPassive := compositeReducedDominance
  newAttentionAtSameTotalRelaxesRestriction := by
    intro h x t b n e _ _ added fresh
    have neq : b ≠ n := fun eq => fresh (eq ▸ added)
    rcases added with ⟨h3,x51,t1,unvarying | second⟩
    · exact (fresh ⟨h3,x51,t1,.inl unvarying⟩).elim
    · have broad := second.2
      subst b
      have narrow : n = .narrow := by
        cases n
        · exact (neq rfl).elim
        · rfl
      subst n
      exact ⟨h3,x51,t1,by decide⟩
  relaxedRestrictionLessensHarm _ _ _ _ _ h := h
  relaxedRestrictionLessensPassivity _ _ _ _ _ _ h := h

theorem compositeActualV09SameJoyUnderRedistributedAttention :
    compositeAttentionLayer.total (3 : Nat) (51 : Nat) true .broad =
      compositeAttentionLayer.total (3 : Nat) (51 : Nat) true .narrow ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    compositeAttentionLayer.harmsLess (3 : Nat) (51 : Nat) true .broad .narrow ∧
    compositeAttentionLayer.isLessPassive (3 : Nat) (51 : Nat) true .broad .narrow ∧
    compositeAttentionCharge .broad 120 < compositeAttentionCharge .narrow 120 := by
  have keep (c : Nat) : compositeAttentionFocus 3 51 c true .narrow →
      compositeAttentionFocus 3 51 c true .broad := by
    rintro ⟨h,x,t,known | ⟨_,wrong⟩⟩
    · exact ⟨h,x,t,.inl known⟩
    · cases wrong
  have fresh : ¬ compositeAttentionFocus 3 51 108 true .narrow := by
    rintro ⟨_,_,_,notHere | ⟨_,wrong⟩⟩
    · exact (by decide : (108 : Nat) ≠ 120) notHere
    · cases wrong
  have proof := EthicaClosed.ThroughIIIEmbodied.V09WithinOneAffect compositeEmbodied
    compositeAffectionLayer compositeAffectiveRecall compositeAttribution compositeCausalCharge compositeAttentionLayer
    (3 : Nat) (51 : Nat) (120 : Nat) (108 : Nat) true .joy .broad .narrow
    (taggedFinite 3 (by decide)) compositeActualV02DetachedAttentionKeepsJoy.2.1 rfl keep
    ⟨rfl,rfl,rfl,.inr ⟨rfl,rfl⟩⟩ fresh ⟨rfl,rfl,rfl,.inl rfl⟩ rfl (by change (2 : Nat) < 4; decide)
  exact ⟨rfl,proof.1,proof.2.1,proof.2.2.1,proof.2.2.2.2.2⟩

/-- V.13 contributes one observed recall, not one observation for
    every explanatory cue. In this time space there is no second
    distinct recall of that target. -/
theorem compositeActualV13OneRecallNotTwo :
    compositeC.RecallWindow compositeAffectionLayer (3 : Nat) (108 : Nat) (fun _ => True) [true] ∧
    ∀ ts : List Bool, compositeC.RecallWindow compositeAffectionLayer (3 : Nat) (108 : Nat)
      (fun _ => True) ts → ts.length ≤ 1 := by
  have learned : LearnedTogether compositeParts compositeImagination (4 : Nat) (120 : Nat) (108 : Nat) :=
    ⟨false,true,false,⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩,
      ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩⟩
  have seen := compositeC.V13 compositeAffectionLayer compositeAssociation
    (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) (108 : Nat) (fun _ => True) [] true
    rfl trivial (mixedGodAt (O := Bool)) compositeOperation108.own
    (compositeBodyAt 108 (by decide) rfl) (by change (108 : Nat) ≠ 120; decide)
    ⟨List.nodup_nil,by simp⟩ trivial (by simp) learned ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (fun b => b)
  refine ⟨seen.1,?_⟩
  intro ts history
  cases ts with
  | nil => simp
  | cons t rest =>
    cases rest with
    | nil => simp
    | cons v tail =>
      have tTrue : t = true := (history.2 t (by simp)).2.2.1
      have vTrue : v = true := (history.2 v (by simp)).2.2.1
      have notIn := (List.nodup_cons.mp history.1).1
      exact (notIn (by simp [tTrue,vTrue])).elim

/-- The already successful trace cannot count a second time on the same date. -/
theorem compositeActualV13NoDuplicateDate :
    compositeC.RecallWindow compositeAffectionLayer (3 : Nat) (108 : Nat) (fun _ => True) [true] ∧
    ¬ compositeC.RecallWindow compositeAffectionLayer (3 : Nat) (108 : Nat)
      (fun _ => True) [true,true] :=
  ⟨compositeActualV13OneRecallNotTwo.1,
    compositeC.V13RepeatedDateDoesNotExtend compositeAffectionLayer
      (3 : Nat) (108 : Nat) (fun _ => True) [true] true (by simp)⟩

theorem compositeActualV14AdequateAspectAndImmanentDependence :
    ∀ o : Bool, ∃ e : Nat, ∃ i q : IdeaCoordinate,
      compositeMotion.jointlyDeterminesEffect (4 : Nat) e o ∧
      featureConceptualEdgeBase.ConceivedThroughGod (0 : Nat) e ∧
      featureConceptualEdgeBase.causes (0 : Nat) (.existence e) ∧ featureConceptualEdgeBase.InGod (0 : Nat) e ∧
      featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) o ∧
      compositeNotion.isIdeaOfFeature q (compositeDivineKnowledge.divineEssenceFeature (0 : Nat)) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) q ∧
      featureConceptualEdgeEpisode.AdequateIdea q ∧ i ≠ q := by
  intro o
  let e : Nat := if o then 120 else 108
  have body : featureConceptualEdgeEpisode.Body e := by
    cases o
    · exact compositeBodyAt 108 (by decide) rfl
    · exact compositeBodyAt 120 (by decide) rfl
  have joint : compositeMotion.jointlyDeterminesEffect (4 : Nat) e o := by
    cases o
    · exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  have notGod : e ≠ 0 := by cases o <;> decide
  obtain ⟨g,i,q,hg,via,rep,_,feature,seen,adequate⟩ :=
    compositeC.V14AtRecognizedChange compositeAffectionLayer compositeCommonLayer
      (3 : Nat) (4 : Nat) e (4 : Nat) o rfl trivial trivial ⟨rfl,rfl⟩
      featureOwnBody body compositeSharedBodyFeature joint ⟨joint,rfl⟩
  obtain ⟨g',hg',inside,_,_⟩ := EthicaPartI.Extended.I18 featureExtendedI
  have isZero : g = (0 : Nat) := hg.1.1
  have isZero' : g' = (0 : Nat) := hg'.1.1
  subst g; subst g'
  have he := (inside e trivial).resolve_left (fun x => notGod x.1)
  exact ⟨e,i,q,joint,via,he.1,he.2,rep,feature,seen,adequate,
    fun eq => Sum.noConfusion (rep.1.symm.trans (eq.trans feature.1))⟩

/-- In the current episode layer, external attribution is defined
    through the finite cues and their effects. Immanent explanation
    and imagined external cue must not be identified. -/
theorem compositeV15TwoComparabilityObstructions :
    (¬ ∃ e : Nat, compositeMotion.jointlyDeterminesEffect (4 : Nat) e false ∧
      compositeMotion.jointlyDeterminesEffect (4 : Nat) e true) ∧
    (∀ h x : Nat, ∀ t : Bool, ¬ compositeAffectiveRecall.attributesExternally h (0 : Nat) x t) := by
  refine ⟨?_,?_⟩
  · rintro ⟨e,a,b⟩
    have e108 := (a.2.resolve_right (fun p => Bool.noConfusion p.2)).1
    have e120 := (b.2.resolve_left (fun p => Bool.noConfusion p.2)).1
    exact (by decide : (108 : Nat) ≠ 120) (e108.symm.trans e120)
  · intro h x t
    rintro (evoked | directlyCaused)
    · rcases evoked.1 with f | s <;> omega
    · rcases directlyCaused.1 with f | s <;> omega

theorem compositeV17TruthOfPerceptNotAdequacy :
    compositeTruth.referredToGodAsComplete (Sum.inl 8) ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inl 8) ∧
    ¬ featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 8) ∧
    ¬ Nonempty (EthicaClosed.ThroughIIIEmbodied.DivinePassivityScope compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositeTruth) := by
  have full : compositeTruth.referredToGodAsComplete (Sum.inl 8) := .inl rfl
  have trueIdea := (compositeC.II32 compositeTruth (Sum.inl 8) full).2
  have incomplete : ¬ featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 8) :=
    fun proof => (compositeAdequacyIffNotFragmentary _).mp proof (.inr rfl)
  exact ⟨full,trueIdea,incomplete,fun ⟨L⟩ => incomplete
    (L.truthIsAdequacyInCompleteDivineScope (Sum.inl 8) full trueIdea)⟩

theorem compositeActualV17ImpassiveWithoutGlobalTruthBridge :
    (∀ x : Nat, ¬ compositeAffect.Suffers (0 : Nat) x) ∧
    (∀ (x : Nat) (t : Bool), ¬ compositeAffectiveRecall.experienced (0 : Nat) x t) ∧
    compositeAffect.Suffers (3 : Nat) (5 : Nat) := by
  refine ⟨?_,?_,compositeActualIII01III03ScopedOrigins.2.1⟩
  · intro x
    rintro ⟨_,contributes,notClear⟩
    rcases contributes with exactNature | lx
    · exact notClear exactNature
    · have x2 : x = 2 := lx
      subst x
      exact notClear (.inl ⟨rfl,by decide⟩)
  · intro x t experienced
    exact (by decide : (0 : Nat) ≠ 3) experienced.1

/-- Adequate recognition and finite sadness coexist. The operation's
    existing adequate source realizes 106, not the token 52. -/
theorem compositeActualV18AdequateConceptionDoesNotReclassifySadness :
    compositeNotion.isIdeaOfFeature (Sum.inr 4) (compositeDivineKnowledge.divineEssenceFeature (0 : Nat)) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (52 : Nat) := by
  refine ⟨compositeActualII45ToII47DivineAspect.2.2.1,compositeCommonSeedAdequate,
    compositeCommonInputRealizesAction,compositeActualIII19III20OneImageTwoResponseTokens.2.1,?_⟩
  rintro ⟨formalMode, _, realization⟩
  rcases realization.2.2 with active | inadequate
  · exact (by decide : (52 : Nat) ≠ 106) active.2
  · exact (by decide : (52 : Nat) ≠ 5) inadequate.2

/-- The absence of divine passion and finite sadness in the
    presence of an adequate idea are compatible in one model. -/
theorem compositeV17V18DivineSubjectAndFiniteSadnessStayDistinct :
    (∀ x : Nat, ¬ compositeAffect.Suffers (0 : Nat) x) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (52 : Nat) :=
  ⟨compositeActualV17ImpassiveWithoutGlobalTruthBridge.1,
   compositeActualV18AdequateConceptionDoesNotReclassifySadness.2⟩

theorem compositeActualV19OrdinaryReciprocationExcluded :
    (∀ h : Nat, ¬ ∃ (x : Nat) (t : Bool),
      compositeEmbodied.DirectedEpisode compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (0 : Nat) h x t .joy) ∧
    compositeAffectiveRecall.experienced (3 : Nat) (51 : Nat) true := by
  exact ⟨fun _ ⟨x,t,love⟩ => compositeActualV17ImpassiveWithoutGlobalTruthBridge.2.1 x t love.1.1,
    compositeActualIII14III15RecalledJoy.1⟩

/-- This identifies a missing hypothesis of V.20 on this particular
    carrier, not a negation of possible shared intellectual love. -/
theorem compositeV20OrdinaryExistingLoveNotGiven :
    (∀ t : Bool, ¬ compositeEmbodied.AffectiveOrientation compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution (3 : Nat) (0 : Nat) t .joy) ∧
    ¬ Nonempty (EthicaClosed.ThroughIIIEmbodied.QualitativeImageEffort
      compositeEmbodied compositeAffectionLayer compositePresentedPower) :=
  ⟨fun t ⟨x,_,attributed⟩ => compositeV15TwoComparabilityObstructions.2 (3 : Nat) x t attributed,
    compositeOldImageEffortIdentityImpossible compositePresentedPower⟩

/-- An accessible common notion is a rational premise; a third-kind
    conclusion needs an actual derivation of a singular essence from
    that adequate attribute seed. It is not obtained by relabeling
    the ordinary perception. -/
def compositeJoinedKnowledgeRoutes : KnowledgeRoutes featureConceptualEdgeEpisode :=
  { compositeKnowledgeRoutes with
    learnedFromCommonNotions h i := compositeKnowledgeRoutes.learnedFromCommonNotions h i ∨
      compositeCommonLayer.asCommon h (4 : Nat) i
    proceedsFromAdequateAttributeEssence h q :=
      ∃ (g a x : Nat) (i : IdeaCoordinate),
        compositeIntuitiveCausal.attributeEssence g a i ∧
        compositeIntuitiveCausal.explainsSingularEssence q x ∧
        compositeActualDerivation.followsInMind [i] q h ∧ featureConceptualEdgeEpisode.AdequateIdea i }

theorem compositeJoinedKnowledgeBridges :
    KnowledgeKindBridges featureConceptualEdgeEpisode compositeJoinedKnowledgeRoutes compositeTruth compositeJudgment where
  b41IncompleteFalseJudgmentArisesFromFirstOrigin := compositeKnowledgeBridges.b41IncompleteFalseJudgmentArisesFromFirstOrigin
  b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea := by
    intro h i route
    rcases route with (old | recognized) | third
    · exact compositeKnowledgeBridges.b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea h i (.inl old)
    · obtain ⟨who,_,token⟩ := recognized
      subst h; subst i
      have seen := compositeActualII45ToII47DivineAspect.2.2.2.1
      exact ⟨seen,compositeCommonSeedAdequate,seen,compositeCommonSeedAdequate⟩
    · obtain ⟨g,a,x,k,feature,term,derived,adequate⟩ := third
      have atSeed := feature.2.2
      subst k
      have who : h = (3 : Nat) := derived.2.2
      subst h
      have proof := compositeC.II40 compositeActualDerivation (3 : Nat) [Sum.inr 4] i
        rfl trivial derived (fun j mem =>
          (List.mem_singleton.mp mem).symm ▸ ⟨compositeActualII45ToII47DivineAspect.2.2.2.1,adequate⟩)
      exact ⟨proof.1,proof.2,proof⟩
  b42DiscriminationRequiresAdequateAssessment := compositeKnowledgeBridges.b42DiscriminationRequiresAdequateAssessment
  b42AdequateDiscriminationExhaustsRationalAndIntuitiveRoutes _ _ h _ := .inl (.inl h.1)
  b42NoFirstOriginAloneSuffices := by
    intro h i first no
    exact compositeKnowledgeBridges.b42NoFirstOriginAloneSuffices h i first (fun other =>
      other.elim (fun s => no (.inl (.inl s))) False.elim)

def compositeIntuitiveDesire :
    EthicaClosed.ThroughIIConstitution.DesireForIntuitiveDerivation compositeC compositeJoinedKnowledgeRoutes
      compositeActualDerivation where
  desiresThrough (h : Nat) (i : IdeaCoordinate) :=
    featureConceptualEdgeEpisode.AdequateIdea i ∧ compositeCommonLayer.asCommon h (4 : Nat) i
  producesIntuitiveUnderstandingFrom (h : Nat) (i q : IdeaCoordinate) :=
    compositeCommonLayer.asCommon h (4 : Nat) i ∧
      IsKind featureConceptualEdgeEpisode compositeJoinedKnowledgeRoutes h q .third
  productiveIntuitiveDesireNeedsAdequateSource _ _ h := h.1
  carriedThroughThisSecondKindPremise := by
    intro h i q ps second member derived third _ _
    have who := derived.2.2
    have token := List.mem_singleton.mp (derived.1 ▸ member : i ∈ [Sum.inr 4])
    exact ⟨⟨who,rfl,token⟩,third⟩
  realizesDesireForThisKnowledge _ i _ h := ⟨h.1.2.2.symm ▸ compositeCommonSeedAdequate,h.1⟩

theorem compositeActualV28OneRationalSeedAndOneIntuitiveConclusion :
    (∀ i, IsKind featureConceptualEdgeEpisode compositeJoinedKnowledgeRoutes (3 : Nat) i .first →
      ¬ (IsKind featureConceptualEdgeEpisode compositeJoinedKnowledgeRoutes (3 : Nat) i .second ∨
          IsKind featureConceptualEdgeEpisode compositeJoinedKnowledgeRoutes (3 : Nat) i .third) →
      ¬ compositeIntuitiveDesire.desiresThrough (3 : Nat) i) ∧
    compositeIntuitiveDesire.producesIntuitiveUnderstandingFrom (3 : Nat) (Sum.inr 4) (Sum.inr 6) ∧
    compositeIntuitiveDesire.desiresThrough (3 : Nat) (Sum.inr 4) := by
  exact compositeC.V28 compositeJoinedKnowledgeRoutes compositeTruth compositeJudgment
    compositeJoinedKnowledgeBridges compositeActualDerivation compositeIntuitiveDesire (3 : Nat) rfl trivial
    [Sum.inr 4] (Sum.inr 4) (Sum.inr 6) (.inr ⟨rfl,rfl,rfl⟩) (by simp) compositeActualII40AndIII01Scope.1
    ⟨(0 : Nat),(1 : Nat),(6 : Nat),Sum.inr 4,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,
      compositeActualII40AndIII01Scope.1,compositeCommonSeedAdequate⟩
    (fun i mem => (List.mem_singleton.mp mem).symm ▸
      ⟨compositeActualII45ToII47DivineAspect.2.2.2.1,compositeCommonSeedAdequate⟩)

/-- The intellectual route assembled in V.28 is real in the model,
    but its chosen seed names attribute 1 while the target 6 is a
    mode of attribute 2. A same-attribute premise would not hold. -/
theorem compositeActualV24AttributeOfTargetAndOfSeedAreNotIdentical :
    featureConceptualEdgeBase.expressesAttributeDeterminately (6 : Nat) (2 : Nat) ∧
    ¬ featureConceptualEdgeBase.expressesAttributeDeterminately (6 : Nat) (1 : Nat) ∧
    compositeIntuitiveCausal.attributeEssence (0 : Nat) (1 : Nat) (Sum.inr 4) ∧
    IsKind featureConceptualEdgeEpisode compositeJoinedKnowledgeRoutes (3 : Nat) (Sum.inr 6) .third := by
  obtain ⟨g,hg,all⟩ := EthicaPartI.Extended.I25c featureExtendedI
  have other : (6 : Nat) ≠ g := by rw [hg.1.1]; decide
  obtain ⟨_,a,_,_,expr⟩ := all (6 : Nat) trivial other
  have which : a = (2 : Nat) := expr.2
  subst a
  exact ⟨expr,fun wrong => (by decide : (1 : Nat) ≠ 2) wrong.2,
    ⟨rfl,rfl,rfl⟩,compositeActualV28OneRationalSeedAndOneIntuitiveConclusion.2.1.2⟩

/-- The very idea used as an attribute-one seed can be a necessary
    aspect of this person's body without making the singular target
    express attribute one. -/
theorem compositeV23V24SameEssentialSeedNotTargetsExpression :
    compositeEternalAspect.contributesToMindEssence (Sum.inr 4) (3 : Nat) ∧
    featureConceptualEdgeBase.ExistsNecessarily (featureConceptualEdgeEpisode.ideaMode (Sum.inr 4)) ∧
    compositeIntuitiveCausal.attributeEssence (0 : Nat) (1 : Nat) (Sum.inr 4) ∧
    featureConceptualEdgeBase.expressesAttributeDeterminately (6 : Nat) (2 : Nat) ∧
    ¬ featureConceptualEdgeBase.expressesAttributeDeterminately (6 : Nat) (1 : Nat) := by
  obtain ⟨_,_,_,part,necessary,_⟩ := compositeActualV22V23SameBodyEssence
  obtain ⟨expresses,notSame,seed,_⟩ := compositeActualV24AttributeOfTargetAndOfSeedAreNotIdentical
  exact ⟨part,necessary,seed,expresses,notSame⟩

/-- III.7 and IV.22's corollary identify the same operative effort
    behind this actual act. They do not compare it with every other
    cognitive virtue. -/
theorem compositeActualV25IntuitiveActKeepsOwnEffort :
    IsKind featureConceptualEdgeEpisode compositeJoinedKnowledgeRoutes (3 : Nat) (Sum.inr 6) .third ∧
    featureConceptualEdgeEpisode.ideaMode (Sum.inr 6) = (106 : Nat) ∧
    compositeEthicalVocabulary.VirtuousPower (3 : Nat) (106 : Nat) ∧
    compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    compositePractical.properUtilityBasis (3 : Nat) (106 : Nat) := by
  have virtue := compositeActualIV22cReasonedActionHasUtilityBasis
  have essence := compositeActualIII01III03ScopedOrigins.1.1
  have strives := ((compositeThroughIIIPersistence.III07 (3 : Nat) (taggedFinite 3 (by decide))).1
    (106 : Nat)).mp essence
  exact ⟨compositeActualV28OneRationalSeedAndOneIntuitiveConclusion.2.1.2,rfl,virtue.1,strives,virtue.2⟩

inductive CompositeIntuitionStage | withoutPremise | withPremise
  deriving DecidableEq

def compositeReadyForOneIntuition (h x : Nat) (s t : CompositeIntuitionStage) : Prop :=
  h = 3 ∧ x = 6 ∧ s = .withoutPremise ∧ t = .withPremise ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea h (Sum.inr 4) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4)

/-- All three ordered predicates are restricted to the same constructive
    reading, not an estimate of unobserved motivational strength. -/
def compositeIntuitiveAptitude :
    EthicaClosed.ThroughII.AptitudeForIntuition compositeC.toThroughII CompositeIntuitionStage where
  betterDisposedFor := compositeReadyForOneIntuition
  moreDeterminedToUnderstand := compositeReadyForOneIntuition
  desiresThatUnderstandingMore := compositeReadyForOneIntuition
  sameIntuitiveEnd (h x : Nat) _ _ := h = 3 ∧ x = 6
  largerAptitudeIsMoreDeterminationInSameRespect _ _ _ _ _ h := h
  determinationForSameOperationOrdersDesire _ _ _ _ _ h := h

theorem compositeActualV26EpistemicStagesShareOneIntuitiveEnd :
    compositeIntuitiveAptitude.desiresThatUnderstandingMore (3 : Nat) (6 : Nat) .withoutPremise .withPremise ∧
    compositeIntuitiveDesire.producesIntuitiveUnderstandingFrom (3 : Nat) (Sum.inr 4) (Sum.inr 6) := by
  have more := compositeC.toThroughII.V26 compositeIntuitiveAptitude (3 : Nat) (6 : Nat)
    .withoutPremise .withPremise ⟨rfl,rfl⟩
    ⟨rfl,rfl,rfl,rfl,compositeActualII45ToII47DivineAspect.2.2.2.1,compositeCommonSeedAdequate⟩
  exact ⟨more.2,compositeActualV28OneRationalSeedAndOneIntuitiveConclusion.2.1⟩

/-- One actual intuitive action and the constructive stage
    comparison coexist without an independent motivational ranking. -/
theorem compositeV25V26SameEndEffortAndConstructiveReadiness :
    featureConceptualEdgeEpisode.ideaMode (Sum.inr 6) = (106 : Nat) ∧
    compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    compositeIntuitiveDesire.producesIntuitiveUnderstandingFrom (3 : Nat) (Sum.inr 4) (Sum.inr 6) ∧
    compositeIntuitiveAptitude.desiresThatUnderstandingMore (3 : Nat) (6 : Nat) .withoutPremise .withPremise ∧
    (∀ s t, compositeIntuitiveAptitude.desiresThatUnderstandingMore (3 : Nat) (6 : Nat) s t ↔
      compositeIntuitiveAptitude.betterDisposedFor (3 : Nat) (6 : Nat) s t) ∧
    ¬ compositeIntuitiveAptitude.desiresThatUnderstandingMore (3 : Nat) (6 : Nat)
      .withPremise .withoutPremise := by
  obtain ⟨_,mode,_,effort,_⟩ := compositeActualV25IntuitiveActKeepsOwnEffort
  obtain ⟨desire,derives⟩ := compositeActualV26EpistemicStagesShareOneIntuitiveEnd
  exact ⟨mode,effort,derives,desire,fun _ _ => Iff.rfl,fun reverse => by
    have impossible : CompositeIntuitionStage.withPremise = .withoutPremise := reverse.2.2.1
    cases impossible⟩

theorem compositeActualV27ThirdKindAndItsOwnAdequateReflection :
    IsKind featureConceptualEdgeEpisode compositeJoinedKnowledgeRoutes (3 : Nat) (Sum.inr 6) .third ∧
    ∃ k, featureConceptualEdgeBase.ideatum k =
      .existence (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6)) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧
      featureConceptualEdgeEpisode.AdequateIdea k ∧ featureConceptualEdgeBase.isTrueIdea k ∧
      k ≠ (Sum.inr 6 : IdeaCoordinate) := by
  obtain ⟨k,target,_,_,scope⟩ := compositeActualII43ScopedRationalReflection
  exact ⟨compositeActualV28OneRationalSeedAndOneIntuitiveConclusion.2.1.2,k,target,scope⟩

/-- The conclusion of the actual rational-seed derivation admits a
    distinct adequate reflection of that very conclusion. -/
theorem compositeV27V28SameIntuitiveConclusionReflected :
    compositeIntuitiveDesire.producesIntuitiveUnderstandingFrom (3 : Nat) (Sum.inr 4) (Sum.inr 6) ∧
    compositeIntuitiveDesire.desiresThrough (3 : Nat) (Sum.inr 4) ∧
    IsKind featureConceptualEdgeEpisode compositeJoinedKnowledgeRoutes (3 : Nat) (Sum.inr 6) .third ∧
    ∃ k, featureConceptualEdgeBase.ideatum k =
      .existence (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6)) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧
      featureConceptualEdgeEpisode.AdequateIdea k ∧ featureConceptualEdgeBase.isTrueIdea k ∧
      k ≠ (Sum.inr 6 : IdeaCoordinate) :=
  ⟨compositeActualV28OneRationalSeedAndOneIntuitiveConclusion.2.1,
    compositeActualV28OneRationalSeedAndOneIntuitiveConclusion.2.2,
    compositeActualV27ThirdKindAndItsOwnAdequateReflection⟩

def compositeSocialPresentation :
    EthicaClosed.ThroughIIIEmbodied.PresentedSocialImageTransfer compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositePresentedPower compositePresentedEffort
      compositePresentedFates where
  depictsJoy := compositePresentedFates.preservedImage
  depictsSadness := compositePresentedFates.destroyedImage
  depictsThroughCause (h e x z : Nat) (t : Bool) :=
    h = 3 ∧ e = 108 ∧ t = true ∧ ((z = 120 ∧ x = 51) ∨ (z = 108 ∧ x = 52))
  b21JoyOfOtherFiguresAsPreservation _ _ _ _ _ h := h
  b21SadnessOfOtherFiguresAsDestruction _ _ _ _ _ h := h
  b22CauseAppearsWithOwnAffect := by
    intro h e x z t k picture felt
    rcases picture.2.2.2 with ⟨atCause,atJoy⟩ | ⟨atCause,atSad⟩
    · exact .inl ⟨.inl atCause,atJoy,felt.1⟩
    · exact .inr ⟨.inr ⟨atCause,atSad⟩,felt.1⟩

theorem compositePresentedOpposition :
    EthicaClosed.ThroughIIIEmbodied.PresentedOpposingExclusion compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositePresentedPower compositePresentedEffort
      compositePresentedFates :=
  ⟨fun _ _ _ _ _ _ _ preserved => preserved⟩

theorem compositeActualIII21III23SocialDirectionInOneImage :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    (compositeSocialPresentation.depictsJoy .protect (3 : Nat) (108 : Nat) (51 : Nat) true ∧
      compositeSocialPresentation.depictsSadness .exclude (3 : Nat) (108 : Nat) (51 : Nat) true ∧
      compositeSocialPresentation.depictsSadness .protect (3 : Nat) (108 : Nat) (52 : Nat) true ∧
      compositeSocialPresentation.depictsJoy .exclude (3 : Nat) (108 : Nat) (52 : Nat) true) := by
  have h := compositeOperation108
  have body := compositeBodyAt 108 (by decide) rfl
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have joy := compositeActualIII19III20OneImageTwoResponseTokens.2.2.1
  have sad := compositeActualIII19III20OneImageTwoResponseTokens.2.1
  have prior := compositeActualIII17SameObjectOpposedOrientations
  have align := compositeEmbodied.III21PresentedDirection compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates compositeSocialPresentation
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (51 : Nat) false true rfl (taggedFinite 3 (by decide))
    hg h.own body h.bodily (fun b => b) prior.1
  have invert := compositeEmbodied.III23PresentedDirection compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates compositeSocialPresentation
    compositePresentedOpposition (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (52 : Nat) false true rfl
    (taggedFinite 3 (by decide)) hg h.own body h.bodily (fun b => b) prior.2.1
  have loss := compositeActualIII19III20OneImageTwoResponseTokens.1
  exact ⟨align.1 ⟨rfl,rfl,joy.1⟩,invert.2 ⟨rfl,rfl,sad.1⟩,
    ⟨rfl,rfl,joy.1⟩,⟨loss,rfl,joy.1⟩,⟨loss,rfl,sad.1⟩,⟨rfl,rfl,sad.1⟩⟩

/-- The same third party is an ascribed source of joy under either
    stance in the two depicted reactions. It is not made the efficient
    source by attribution. The sadness token has a different registered
    source, which would fail an enforced common third-party reading. -/
theorem compositeActualIII22III24SameAttributedThirdParty :
    (compositeSocialPresentation.depictsJoy .protect (3 : Nat) (108 : Nat) (51 : Nat) true →
      compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (3 : Nat) (120 : Nat) true .joy) ∧
    (compositeSocialPresentation.depictsSadness .exclude (3 : Nat) (108 : Nat) (51 : Nat) true →
      compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (3 : Nat) (120 : Nat) true .joy) ∧
    ¬ compositeAffectiveRecall.efficientSource (120 : Nat) (51 : Nat) ∧
    ¬ compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) (52 : Nat) true := by
  have h := compositeOperation108
  have body := compositeBodyAt 108 (by decide) rfl
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have prior := compositeActualIII17SameObjectOpposedOrientations
  have cause : compositeSocialPresentation.depictsThroughCause (3 : Nat) (108 : Nat) (51 : Nat) (120 : Nat) true :=
    ⟨rfl,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  have align := compositeEmbodied.III22Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates compositeSocialPresentation
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (51 : Nat) (120 : Nat) false true rfl (taggedFinite 3 (by decide))
    hg h.own body h.bodily (fun b => b) prior.1 cause
  have invert := compositeEmbodied.III24Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates compositeSocialPresentation
    compositePresentedOpposition (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (51 : Nat) (120 : Nat) false true rfl
    (taggedFinite 3 (by decide)) hg h.own body h.bodily (fun b => b) prior.2.1 cause
  refine ⟨align.1,invert.2,compositeActualIII14III15RecalledJoy.2.2,?_⟩
  rintro (evoked | cause')
  · exact (by decide : (52 : Nat) ≠ 51) evoked.2.1
  · rcases cause'.1 with first | second
    · exact (by decide : (52 : Nat) ≠ 50) first.2
    · exact (by decide : (120 : Nat) ≠ 108) second.1

/-- A response token is not an external object that alters body 4.
    The III.25/26 interface must not get the needed new presentation
    by substituting the numerical token of felt joy or sadness. -/
theorem compositeIII25III26ResponseTokensNotPresentedExternalBodies :
    (∀ o : Bool, ¬ compositeImagination.affectAt (4 : Nat) (51 : Nat) o true) ∧
    (∀ o : Bool, ¬ compositeImagination.affectAt (4 : Nat) (52 : Nat) o true) := by
  constructor <;> intro o b <;> rcases b.1.2 with side | side <;> omega

def compositePredicatedPair (h e u x : Nat) (o t : Bool) : Prop :=
  h = 3 ∧ (e = 108 ∨ e = h) ∧ u = 120 ∧ o = true ∧ t = true ∧ (x = 51 ∨ x = 52)

def compositePredicatedEffort :
    EthicaClosed.ThroughIIIEmbodied.PredicatedPresentationEffort compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositePresentedPower compositePresentedEffort where
  pairedPresentation := compositePredicatedPair
  affirmsOf h e u t := (∃ x o, compositePredicatedPair h e u x o t) ∧
    compositePresentedEffort.tendsTowardImage h u t
  rejectsOf h e u t := (∃ x o, compositePredicatedPair h e u x o t) ∧
    compositePresentedEffort.avoidsImage h u t
  favorable := by
    intro h b e u x o i t same _ _ _
    exact .inr same.1
  harmful := by
    intro h b e u x o i t same _ here _
    obtain ⟨_,_,_,_,_,rep,_,_⟩ := here
    exact .inr ⟨rep.1,same.1⟩
  seeksAsAffirmativeEffort _ _ _ x o _ same motion := ⟨⟨x,o,same⟩,motion⟩
  avoidsAsNegativeEffort _ _ _ x o _ same motion := ⟨⟨x,o,same⟩,motion⟩

/-- The predication about 108 uses the present image of 120 under the
other bodily operation, not an image with response token 51 or 52 as
its external object. Affirmation and rejection are opposed efforts
from two differently classified response inputs, not truth values. -/
theorem compositeActualIII25III26ResponseAndContentSeparate :
    compositePredicatedEffort.affirmsOf (3 : Nat) (108 : Nat) (120 : Nat) true ∧
    compositePredicatedEffort.rejectsOf (3 : Nat) (108 : Nat) (120 : Nat) true ∧
    (compositeSocialPresentation.depictsSadness .exclude (3 : Nat) (108 : Nat) (51 : Nat) true →
      compositePredicatedEffort.affirmsOf (3 : Nat) (108 : Nat) (120 : Nat) true) ∧
    (compositeSocialPresentation.depictsJoy .exclude (3 : Nat) (108 : Nat) (52 : Nat) true →
      compositePredicatedEffort.rejectsOf (3 : Nat) (108 : Nat) (120 : Nat) true) := by
  let a := compositeOperation108
  let b := compositeOperation120
  have aBody := compositeBodyAt 108 (by decide) rfl
  have bBody := compositeBodyAt 120 (by decide) rfl
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  let pic : EthicaClosed.ThroughIIIEmbodied.PresentImageEpisode compositeEmbodied compositeAffectionLayer
      (3 : Nat) (4 : Nat) (120 : Nat) true :=
    ⟨true,bBody,b.bodily,fun z => z⟩
  have prior := compositeActualIII17SameObjectOpposedOrientations
  have linked1 : compositePredicatedEffort.pairedPresentation (3 : Nat) (108 : Nat) (120 : Nat) (51 : Nat) pic.operation true :=
    ⟨rfl,.inl rfl,rfl,rfl,rfl,.inl rfl⟩
  have linked2 : compositePredicatedEffort.pairedPresentation (3 : Nat) (108 : Nat) (120 : Nat) (52 : Nat) pic.operation true :=
    ⟨rfl,.inl rfl,rfl,rfl,rfl,.inr rfl⟩
  have aligned1 := compositeEmbodied.III25Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates compositeSocialPresentation
    compositePredicatedEffort (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (120 : Nat) (51 : Nat) false true
    rfl (taggedFinite 3 (by decide)) hg a.own pic linked1 (.inr ⟨prior.1,aBody,a.bodily,fun z => z⟩)
  have aligned2 := compositeEmbodied.III25Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates compositeSocialPresentation
    compositePredicatedEffort (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (120 : Nat) (52 : Nat) false true
    rfl (taggedFinite 3 (by decide)) hg a.own pic linked2 (.inr ⟨prior.1,aBody,a.bodily,fun z => z⟩)
  have inverted1 := compositeEmbodied.III26Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates compositeSocialPresentation
    compositePredicatedEffort compositePresentedOpposition (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat)
    (120 : Nat) (51 : Nat) false true rfl (taggedFinite 3 (by decide)) hg a.own aBody a.bodily
    (fun z => z) pic linked1 prior.2.1
  have inverted2 := compositeEmbodied.III26Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates compositeSocialPresentation
    compositePredicatedEffort compositePresentedOpposition (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat)
    (120 : Nat) (52 : Nat) false true rfl (taggedFinite 3 (by decide)) hg a.own aBody a.bodily
    (fun z => z) pic linked2 prior.2.1
  have depictions := compositeActualIII21III23SocialDirectionInOneImage.2.2
  exact ⟨aligned1.1 depictions.1, aligned2.2 depictions.2.2.1,inverted1.1,inverted2.2⟩

def compositeSelfPraiseAt (h k u : Nat) (t : Bool) : Prop :=
  h = 3 ∧ k = 108 ∧ u = 120 ∧ t = true

/-- In this witness the report about the selected quality rates it
as 2 against a separately fixed measure 1. The rating is not inferred
from the feeling or from a general claim that affirmation is true. -/
def compositePresentedPraiseAt (reference : Nat) :
    EthicaClosed.ThroughIIIEmbodied.PresentedInwardPraise compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositePresentedPower compositePresentedEffort
      compositePredicatedEffort where
  seesOverpraiseFrom h k u x t := compositeSelfPraiseAt h k u t ∧ x = (51 : Nat) ∧ reference < 2
  acceptsInOwnName h k u t := compositeSelfPraiseAt h k u t ∧ compositePredicatedEffort.affirmsOf h h u t
  esteemOfSelfBeyondMeasure h u t :=
    ∃ k, compositeSelfPraiseAt h k u t ∧ compositePredicatedEffort.affirmsOf h h u t ∧ reference < 2
  selfLove (h : Nat) (t : Bool) := h = 3 ∧ t = true
  samePraiseBringsJoy := by
    intro h k u x t praised
    rcases praised with ⟨⟨eh,_,_,et⟩,ex,_⟩
    subst h; subst x; subst t
    exact compositeActualIII21III23SocialDirectionInOneImage.1
  affirmativeEffortAdmitsSamePraise _ _ _ _ _ praised effort := ⟨praised.1,effort⟩
  acceptedOverpraiseUnderSelfLoveInflatesEstimate _ k _ _ _ praised accepted _ :=
    ⟨k,accepted.1,accepted.2,praised.2.2⟩

def compositePresentedPraise := compositePresentedPraiseAt 1

theorem compositeActualIV49SelfPredicationOfSamePraise :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    compositePresentedPraise.acceptsInOwnName (3 : Nat) (108 : Nat) (120 : Nat) true ∧
    compositePresentedPraise.esteemOfSelfBeyondMeasure (3 : Nat) (120 : Nat) true ∧
    ¬ compositePresentedPraise.esteemOfSelfBeyondMeasure (3 : Nat) (108 : Nat) true := by
  let occurrence := compositeOperation120
  let img : EthicaClosed.ThroughIIIEmbodied.PresentImageEpisode compositeEmbodied compositeAffectionLayer
      (3 : Nat) (4 : Nat) (120 : Nat) true :=
    ⟨true,compositeBodyAt 120 (by decide) rfl,occurrence.bodily,fun z => z⟩
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have paired : compositePredicatedEffort.pairedPresentation (3 : Nat) (3 : Nat) (120 : Nat) (51 : Nat)
      img.operation true := ⟨rfl,.inr rfl,rfl,rfl,rfl,.inl rfl⟩
  have route := compositeEmbodied.IV49Presented compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    compositePresentedPower compositePresentedEffort compositePredicatedEffort compositePresentedPraise
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (120 : Nat) (51 : Nat) true rfl
    (taggedFinite 3 (by decide)) hg occurrence.own img paired ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,by decide⟩ ⟨rfl,rfl⟩
  refine ⟨route.1,route.2.1,route.2.2,?_⟩
  rintro ⟨k,scope,_,_⟩
  exact (by decide : (108 : Nat) ≠ 120) scope.2.2.1

/-- An evaluation is tied to its exact bodily occurrence and its
reflection. Shared coordinates of the idea alone cannot fix the
evaluand or the direction of the evaluation. -/
theorem compositeIV14SameTruthAndEvaluationNeedNotRestrain :
    let E := compositeScopedConsciousEvaluation True True
    featureConceptualEdgeBase.isTrueIdea (Sum.inl 219) ∧
    E.consciouslyUptakes (3 : Nat) (Sum.inl 8) (Sum.inl 219) ∧
    E.concerns (3 : Nat) (4 : Nat) (4 : Nat) true ∧
    E.joyAs (3 : Nat) (4 : Nat) true (Sum.inl 8) ∧
    ¬ E.concerns (3 : Nat) (4 : Nat) (4 : Nat) false ∧
    E.concerns (3 : Nat) (108 : Nat) (4 : Nat) false ∧
    E.sadnessAs (3 : Nat) (4 : Nat) false (Sum.inl 8) ∧
    featurePressure true true (5 : Nat) < featurePressure true false (5 : Nat) ∧
    ¬ featurePressure false true (5 : Nat) < featurePressure false false (5 : Nat) := by
  dsimp only
  have reflected := compositeActualIV08ConsciousGoodDoesNotEndPassivity.2.1
  have comparisons := compositeActualIV07ScopedCountermeasure.2.2.2
  refine ⟨trivial,reflected,⟨⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl⟩,
    ?_,⟨⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,trivial⟩,comparisons⟩
  rintro ⟨_,same | other⟩
  · cases same.1
  · exact (by decide : (4 : Nat) ≠ 108) other.2

/-- Reuse I.36 and III.1 to classify an act at the reflection of
the good-identifying occurrence. But adequacy, truth and an act
do not make it a desire in the independently fixed III.9 reading. -/
theorem compositeIV15TrueAdequateEvaluationDoesNotIdentifyDesire :
    (compositeScopedEthicalVocabulary True True).Good (3 : Nat) (4 : Nat) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 219) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 219) (106 : Nat) ∧
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    ¬ (∃ d, compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 219) d ∧
      compositeAffectiveRecall.Desire (3 : Nat) d true) := by
  have noFragment : ¬ compositeFragmentaryInput (Sum.inl 219) := by simp [compositeFragmentaryInput]
  have adequate := (compositeAdequacyIffNotFragmentary (Sum.inl 219)).mpr noFragment
  have about := compositeActualIV08ScopedObstruction True True
  obtain ⟨f,edge⟩ := EthicaPartI.Extended.I36 featureExtendedI
    (featureConceptualEdgeEpisode.ideaMode (Sum.inl 219)) trivial
  have leads : compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 219) (106 : Nat) :=
    ⟨f,edge,rfl,edge,.inl ⟨noFragment,rfl⟩⟩
  have active := ((compositeThroughIIIAgency.III01 (3 : Nat) (Sum.inl 219) rfl trivial
    compositeActualII22ProperReflection.2.1).2 (106 : Nat) leads).1 adequate
  refine ⟨about.1,adequate,leads,active,?_⟩
  rintro ⟨d,⟨_,_,_,_,classifies⟩,desire⟩
  have isAct := (classifies.resolve_right (fun p => noFragment p.1)).2
  subst d
  exact (by decide : (106 : Nat) ≠ 120) desire.1.1

def compositeEarlierImitation :
    EthicaClosed.ThroughIIIEmbodied.EarlierScopedImitation compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution where
  similarInThisOperation (b e : Nat) (o : Bool) :=
    b = 4 ∧ e = 108 ∧ o = false ∧ compositeMotion.jointlyDeterminesEffect b e o
  depictsAffect (h : Nat) i (e y : Nat) (t : Bool) k :=
    h = 3 ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ e = 108 ∧ y = 110 ∧ t = false ∧
      k = EthicaClosed.ThroughIIIEmbodied.ImitatedKind.joy
  responseOfSameKind (b : Nat) (o : Bool) i (x : Nat) k :=
    b = 4 ∧ o = false ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ x = 51 ∧
      k = EthicaClosed.ThroughIIIEmbodied.ImitatedKind.joy
  similarOperationProvidesResponse _ _ _ _ _ _ _ _ similarity rep _ _ depicted :=
    ⟨(51 : Nat),similarity.1,similarity.2.2.1,rep.1,rfl,depicted.2.2.2.2.2⟩
  neutralObserverFeelsSameKind := by
    intro h b e o i x t k own _ _ _ related
    have who := own.1
    have item := related.2.2.2.1
    have sign := related.2.2.2.2
    subst h; subst x; subst k
    refine ⟨⟨rfl,.inr (.inl ⟨rfl,?_⟩)⟩,rfl⟩
    cases t
    · exact .inl rfl
    · exact .inr ⟨rfl,rfl,Sum.inl 8,compositeActualII22ProperReflection.1,
        compositeTwoDistinctExternalContributorsSamePercept.1⟩
  depictsCause (h : Nat) i (e z : Nat) (t : Bool) :=
    h = 3 ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ e = 108 ∧ z = 120 ∧ t = false
  attributedCauseInSameImage := by
    intro h b e o i y x z t k _ cause _ related felt
    have sign := related.2.2.2.2
    subst k
    exact .inl ⟨.inl cause.2.2.2.1,related.2.2.2.1,felt.1⟩

theorem compositeNoStrictlyEarlierStageInRecordedModel (h e : Nat) :
    compositeEmbodied.NoEarlierLoveOrHate compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution h e false := by
  intro t before ne
  exact (ne (before.resolve_right Bool.noConfusion)).elim

theorem compositeActualIII27EarlierNeutralityWithCurrentJoy :
    (∃ i x, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) false ∧
      compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) i false ∧
      compositeEarlierImitation.responseOfSameKind (4 : Nat) false i x .joy ∧
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (3 : Nat) x false .joy) ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (120 : Nat) false .joy ∧
    ¬ compositeAffectiveRecall.efficientSource (120 : Nat) (51 : Nat) := by
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have body := compositeBodyAt 108 (by decide) rfl
  have initial : compositeImagination.affectAt (4 : Nat) (108 : Nat) false false :=
    ⟨compositeOperation108.bodily.1,.inr (.inl rfl),.inl rfl⟩
  have expressed : ∀ i, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) false →
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) i false →
    compositeEarlierImitation.depictsAffect (3 : Nat) i (108 : Nat) (110 : Nat) false .joy ∧
    compositeEarlierImitation.depictsCause (3 : Nat) i (108 : Nat) (120 : Nat) false :=
    fun _ rep _ => ⟨⟨rfl,rep.1,rfl,rfl,rfl,rfl⟩,⟨rfl,rep.1,rfl,rfl,rfl⟩⟩
  exact ⟨compositeEmbodied.III27AtEarlierNeutrality compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      compositeEarlierImitation (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (110 : Nat) false false .joy rfl trivial
      hg compositeOperation108.own body initial (fun z => z) ⟨rfl,rfl,rfl,initial.1⟩
      (compositeNoStrictlyEarlierStageInRecordedModel 3 108) (fun i rp here => (expressed i rp here).1),
    compositeEmbodied.III27c1JoyAtEarlierNeutrality compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      compositeEarlierImitation (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (110 : Nat) (120 : Nat) false false rfl trivial
      hg compositeOperation108.own body initial (fun z => z) ⟨rfl,rfl,rfl,initial.1⟩
      (compositeNoStrictlyEarlierStageInRecordedModel 3 108)
      (compositeNoStrictlyEarlierStageInRecordedModel 3 120) expressed,
    compositeActualIII14III15RecalledJoy.2.2⟩

def compositePresentedPracticalAim :
    EthicaClosed.ThroughIIIEmbodied.PresentedPracticalAim compositeEmbodied compositeAffectionLayer
      compositePresentedPower compositePresentedEffort where
  sameResultAvailable (h e : Nat) (t : Bool) := h = 3 ∧ e = 120 ∧ t = false
  aimsToProduce h e t := h = (3 : Nat) ∧ e = (120 : Nat) ∧ t = false ∧ compositePresentedEffort.tendsTowardImage h e t
  tendingTowardsAvailableResultSuppliesAim _ _ _ reaches available := ⟨available.1,available.2.1,available.2.2,reaches⟩

theorem compositeActualIII28AimNotLaterExistence :
    compositePresentedPracticalAim.aimsToProduce (3 : Nat) (120 : Nat) false ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (120 : Nat) ∧
    ¬ compositePresentedPracticalAim.sameResultAvailable (3 : Nat) (108 : Nat) false := by
  have initial : compositeImagination.affectAt (4 : Nat) (120 : Nat) true false :=
    ⟨compositeOperation120.bodily.1,.inr (.inl rfl),.inl rfl⟩
  exact ⟨compositeEmbodied.III28PresentedPromote compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    compositePresentedPower compositePresentedEffort compositePresentedFates compositePresentedPracticalAim
    (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) true false rfl (taggedFinite 3 (by decide))
    (mixedGodAt (O := Bool)) compositeOperation120.own (compositeBodyAt 120 (by decide) rfl)
    initial (fun z => z) compositeActualIII27EarlierNeutralityWithCurrentJoy.2.1 ⟨rfl,rfl,rfl⟩,
    compositeActualDelayedTraceAndAssociation.2.1,fun h => (by decide : (108 : Nat) ≠ 120) h.2.1⟩

def compositeEarlierReview :
    EthicaClosed.ThroughIIIEmbodied.PresentedActionReview compositeEmbodied compositeAffectionLayer
      compositePresentedPower compositePresentedEffort compositePresentedPracticalAim where
  reviews (h : Nat) i (e a : Nat) (t : Bool) :=
    h = 3 ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ e = 108 ∧ a = 105 ∧ t = false
  presentsAct (h v a : Nat) (t : Bool) :=
    h = 3 ∧ v = 120 ∧ a = 105 ∧ t = false
  aimsAtAct h a t :=
    ∃ v, h = (3 : Nat) ∧ v = (120 : Nat) ∧ a = (105 : Nat) ∧ t = false ∧
      compositePresentedPracticalAim.aimsToProduce h v t
  sameReviewAndCarrierAim _ _ _ _ v _ _ carrier aims := ⟨v,carrier.1,carrier.2.1,carrier.2.2.1,carrier.2.2.2,aims⟩

theorem compositeActualIII29AimForReviewedActNotAction :
    compositeEarlierReview.aimsAtAct (3 : Nat) (105 : Nat) false ∧
    ¬ compositeAffect.Acts (3 : Nat) (105 : Nat) ∧
    ¬ compositeAffectiveRecall.attributesExternally (3 : Nat) (105 : Nat) (51 : Nat) false := by
  have study : compositeImagination.affectAt (4 : Nat) (108 : Nat) false false :=
    ⟨compositeOperation108.bodily.1,.inr (.inl rfl),.inl rfl⟩
  have carrier : compositeImagination.affectAt (4 : Nat) (120 : Nat) true false :=
    ⟨compositeOperation120.bodily.1,.inr (.inl rfl),.inl rfl⟩
  have says : ∀ i, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) false →
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) i false →
    compositeEarlierImitation.depictsAffect (3 : Nat) i (108 : Nat) (110 : Nat) false .joy ∧
    compositeEarlierImitation.depictsCause (3 : Nat) i (108 : Nat) (120 : Nat) false ∧
    compositeEarlierReview.reviews (3 : Nat) i (108 : Nat) (105 : Nat) false :=
    fun _ rep _ => ⟨⟨rfl,rep.1,rfl,rfl,rfl,rfl⟩,⟨rfl,rep.1,rfl,rfl,rfl⟩,⟨rfl,rep.1,rfl,rfl,rfl⟩⟩
  have routes := compositeEmbodied.III29FromEarlierJoy compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates compositeEarlierImitation
    compositePresentedPracticalAim compositeEarlierReview (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (110 : Nat)
    (105 : Nat) (120 : Nat) false true false rfl (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool))
    compositeOperation108.own (compositeBodyAt 108 (by decide) rfl) (compositeBodyAt 120 (by decide) rfl)
    study (fun z => z) carrier (fun z => z) ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,study.1⟩
    (compositeNoStrictlyEarlierStageInRecordedModel 3 108) (compositeNoStrictlyEarlierStageInRecordedModel 3 120) says
  refine ⟨routes,compositeActualII40AndIII01Scope.2.2.2.2,?_⟩
  rintro (traced | direct)
  · rcases traced.1 with h | h <;> contradiction
  · rcases direct.1 with h | h <;> have bad := h.1 <;> contradiction

def compositeEarlierSelfAssessment :
    EthicaClosed.ThroughIIIEmbodied.AssessmentOfPriorDeed compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositeEarlierImitation compositeSelfKnowledge where
  performedIn h (a : Nat) (o t : Bool) := h = (3 : Nat) ∧ a = 106 ∧ o = false ∧ t = false ∧ compositeAffect.Acts h a
  depictsEffectOfOwnAct (h : Nat) i (e a : Nat) (t : Bool) :=
    h = 3 ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ e = 108 ∧ a = 106 ∧ t = false
  seesSelfAsCause h (a x : Nat) (t : Bool) :=
    compositeSelfKnowledge.knowsSelf h ∧ a = 106 ∧ x = 51 ∧ t = false
  sameDeedIdentifiesCause _ _ _ _ _ _ _ _ _ knows performed _ _ same :=
    ⟨knows,performed.2.1,same.2.2.2.1,performed.2.2.2.1⟩

theorem compositeActualIII30PriorDeedKeepsSelfAttributionScoped :
    (∃ i x, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) false ∧
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) x false .joy ∧
      compositeEarlierSelfAssessment.seesSelfAsCause (3 : Nat) (106 : Nat) x false) ∧
    ¬ compositeEarlierSelfAssessment.seesSelfAsCause (3 : Nat) (105 : Nat) (51 : Nat) false := by
  have study : compositeImagination.affectAt (4 : Nat) (108 : Nat) false false :=
    ⟨compositeOperation108.bodily.1,.inr (.inl rfl),.inl rfl⟩
  have says : ∀ i, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) false →
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) i false →
    compositeEarlierImitation.depictsAffect (3 : Nat) i (108 : Nat) (110 : Nat) false .joy ∧
    compositeEarlierSelfAssessment.depictsEffectOfOwnAct (3 : Nat) i (108 : Nat) (106 : Nat) false :=
    fun _ rep _ => ⟨⟨rfl,rep.1,rfl,rfl,rfl,rfl⟩,⟨rfl,rep.1,rfl,rfl,rfl⟩⟩
  exact ⟨compositeEmbodied.III30AtEarlierNeutrality compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    compositeEarlierImitation compositeReflection compositeMeta compositeSelfKnowledge compositeEarlierSelfAssessment
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (110 : Nat) (106 : Nat) false false .joy rfl trivial (mixedGodAt (O := Bool))
    compositeOperation108.own (compositeBodyAt 108 (by decide) rfl) study (fun z => z) ⟨rfl,rfl,rfl,study.1⟩
    (compositeNoStrictlyEarlierStageInRecordedModel 3 108) says
    ⟨rfl,rfl,rfl,rfl,compositeActualII40AndIII01Scope.2.1⟩,
    fun attribution => (by decide : (105 : Nat) ≠ 106) attribution.2.1⟩

def compositeOldSupport (w : featureConceptualEdgeBase.Case) : Prop :=
  w = featureConceptualEdgeBase.actualCase

def compositeSocialSupport (w : featureConceptualEdgeBase.Case) : Prop :=
  w = featureConceptualEdgeBase.actualCase ∧
  compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    (3 : Nat) (120 : Nat) false .joy

theorem compositeActualIII31SocialReasonNoNewCase :
    compositeOldSupport featureConceptualEdgeBase.actualCase ∧
    compositeSocialSupport featureConceptualEdgeBase.actualCase ∧
    ¬ ∃ w, featureConceptualEdgeBase.isCase w ∧ ¬ compositeOldSupport w ∧
      (compositeOldSupport w ∨ compositeSocialSupport w) := by
  have initial : compositeImagination.affectAt (4 : Nat) (108 : Nat) false false :=
    ⟨compositeOperation108.bodily.1,.inr (.inl rfl),.inl rfl⟩
  have reason := compositeEmbodied.III31JoyAtEarlierNeutrality compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositeEarlierImitation compositeOldSupport compositeSocialSupport
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (110 : Nat) (120 : Nat) false false rfl trivial (mixedGodAt (O := Bool))
    compositeOperation108.own (compositeBodyAt 108 (by decide) rfl) initial (fun z => z) ⟨rfl,rfl,rfl,initial.1⟩
    (compositeNoStrictlyEarlierStageInRecordedModel 3 108) (compositeNoStrictlyEarlierStageInRecordedModel 3 120)
    (fun _ rep _ => ⟨⟨rfl,rep.1,rfl,rfl,rfl,rfl⟩,⟨rfl,rep.1,rfl,rfl,rfl⟩⟩) rfl
    (fun joy => ⟨rfl,joy⟩)
  refine ⟨reason.2.1,reason.2.2,?_⟩
  rintro ⟨w,_,notOld, old | fresh⟩
  · exact notOld old
  · exact notOld fresh.1

def compositeMeansToJoy (h e v : Nat) (t : Bool) : Prop :=
  h = 3 ∧ e = 108 ∧ v = 120 ∧ t = false

def compositePresentedReciprocal (credit : Prop) :
    EthicaClosed.ThroughIIIEmbodied.PresentedReciprocalAim compositeEmbodied compositeAffectionLayer
      compositePresentedPower compositePresentedEffort compositePresentedPracticalAim where
  intendsJoyWhichIsAscribedToSelf h e v t := compositeMeansToJoy h e v t ∧ credit
  meansToOtherJoy := compositeMeansToJoy
  seeksOtherLove h e t :=
    ∃ v, compositeMeansToJoy h e v t ∧ compositePresentedPracticalAim.aimsToProduce h v t ∧ credit
  sameMeansCarriesReciprocalIntention _ _ v _ _ aim means credit := ⟨v,means,aim,credit.2⟩

theorem compositeActualIII33SamePromotionWithoutOrWithReciprocalAim :
    compositePresentedPracticalAim.aimsToProduce (3 : Nat) (120 : Nat) false ∧
    (compositePresentedReciprocal False).meansToOtherJoy (3 : Nat) (108 : Nat) (120 : Nat) false ∧
    ¬ (compositePresentedReciprocal False).seeksOtherLove (3 : Nat) (108 : Nat) false ∧
    (compositePresentedReciprocal True).seeksOtherLove (3 : Nat) (108 : Nat) false := by
  have initial : compositeImagination.affectAt (4 : Nat) (108 : Nat) false false :=
    ⟨compositeOperation108.bodily.1,.inr (.inl rfl),.inl rfl⟩
  obtain ⟨i,x,_,_,same,felt⟩ := compositeActualIII27EarlierNeutralityWithCurrentJoy.1
  have item : x = (51 : Nat) := same.2.2.2.1
  subst x
  have love : compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) false .joy := ⟨(51 : Nat),felt,.inl ⟨.inr rfl,rfl,felt.1⟩⟩
  have aim := compositeActualIII28AimNotLaterExistence.1
  have means : compositeMeansToJoy (3 : Nat) (108 : Nat) (120 : Nat) false := ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨aim,means,(fun ⟨_,_,_,no⟩ => no),
    compositeEmbodied.III33Presented compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      compositePresentedPower compositePresentedEffort compositePresentedFates compositePresentedPracticalAim
      (compositePresentedReciprocal True) (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (120 : Nat) false false
      rfl (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool)) compositeOperation108.own
      (compositeBodyAt 108 (by decide) rfl) initial (fun z => z) love aim means ⟨means,trivial⟩⟩

/-- Appointments for one target. These are permissions for two
different times, not claims of actual possession or continued
existence of the target. -/
def compositeExclusiveAppointment (who target : Nat) (t : Bool) : Prop :=
  target = 120 ∧ who = if t then 3 else 108

theorem compositeActualIII32EarlierRivalBookingNotSameWindow :
    compositeExclusiveAppointment 108 120 false ∧ compositeExclusiveAppointment 3 120 true ∧
    ¬ compositeExclusiveAppointment 3 120 false ∧ (false : Bool) ≠ true ∧
    compositePresentedPracticalAim.aimsToProduce (3 : Nat) (120 : Nat) false := by
  have earlier : compositeExclusiveAppointment 108 120 false := ⟨rfl,rfl⟩
  have later : compositeExclusiveAppointment 3 120 true := ⟨rfl,rfl⟩
  have exclusive := compositeEmbodied.III32ExcludesConcurrentHolding compositeExclusiveAppointment
    (3 : Nat) (108 : Nat) (120 : Nat) false true (by change (3 : Nat) ≠ 108; decide)
    (fun _ _ _ p q => p.2.trans q.2.symm) earlier later
  exact ⟨earlier,later,exclusive.1,exclusive.2,compositeActualIII28AimNotLaterExistence.1⟩

theorem compositeOnlyJoyToken (h x : Nat) (t : Bool)
    (felt : compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution h x t .joy) :
    x = 51 := by
  have direction : compositeContribution h x t = .joy := felt.2
  by_cases eq : x = 51
  · exact eq
  · by_cases other : x = 52
    · simp [compositeContribution,compositeSignedContribution,eq,other] at direction
    · simp [compositeContribution,compositeSignedContribution,eq,other] at direction

/-- The observed reciprocity-directed intention is compatible with
only one available joy token. Any strict same-episode order on such
tokens would have to relate that token strictly to itself. -/
theorem compositeIII34ReciprocalAimDoesNotProvideStrictJoyPair :
    (compositePresentedReciprocal True).seeksOtherLove (3 : Nat) (108 : Nat) false ∧
    ∀ greater : Nat → Nat → Prop, (∀ x, ¬ greater x x) →
    ¬ ∃ j k, compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) j false .joy ∧
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (3 : Nat) k false .joy ∧ greater k j := by
  refine ⟨compositeActualIII33SamePromotionWithoutOrWithReciprocalAim.2.2.2,?_⟩
  rintro greater irrefl ⟨j,k,jFeels,kFeels,more⟩
  have j51 := compositeOnlyJoyToken 3 j false jFeels
  have k51 := compositeOnlyJoyToken 3 k false kFeels
  subst j; subst k
  exact irrefl 51 more

theorem compositeOnlySadnessToken (h x : Nat) (t : Bool)
    (felt : compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution h x t .sadness) :
    x = 52 := by
  have direction : compositeContribution h x t = .sadness := felt.2
  by_cases eq : x = 52
  · exact eq
  · by_cases other : x = 51
    · simp [compositeContribution,compositeSignedContribution,eq,other] at direction
    · simp [compositeContribution,compositeSignedContribution,eq,other] at direction

theorem compositeIII35JointPresenceNoSecondHatred :
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) (Sum.inl 8) true ∧
    compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) true ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .sadness ∧
    ¬ compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (120 : Nat) true .sadness := by
  refine ⟨compositeOperation108.presented,compositeOperation120.presented,
    compositeActualIII17SameObjectOpposedOrientations.2.1,?_⟩
  rintro ⟨z,sad,attributed⟩
  have only := compositeOnlySadnessToken 3 z true sad
  subst z
  exact compositeActualIII22III24SameAttributedThirdParty.2.2.2 attributed

def compositePracticalAgency : EthicaClosed.ThroughIVAgency where
  toThroughIVVirtue := compositeVirtue
  agency := compositeScopedAgency
  individuals := compositeC.humanOrigin
  constitution := compositeC.constitution
  mentalPart := compositeC.partInIntellect

theorem compositeActualIV20IV21OneCapacityOrderAndDesire :
    compositeConatus.SameOperativeProfile (3 : Nat) ∧
    compositePractical.virtueDegree (3 : Nat) < compositePractical.virtueDegree (4 : Nat) ∧
    compositePractical.desiresLivingWell (3 : Nat) ∧ compositePractical.desiresActualLife (3 : Nat) := by
  have degree := compositeVirtue.IV20 (3 : Nat) (4 : Nat) (taggedFinite 3 (by decide))
  have comparison : compositePractical.preservativeCapacity (3 : Nat) <
      compositePractical.preservativeCapacity (4 : Nat) := by change 3 < (4 : Nat); decide
  have seeks : compositePractical.desiresLivingWell (3 : Nat) := ⟨rfl,(106 : Nat),compositeActualIII01III03ScopedOrigins.1⟩
  exact ⟨degree.1,degree.2.1 comparison,seeks,compositeVirtue.IV21 (3 : Nat) (taggedFinite 3 (by decide)) seeks⟩

theorem compositeActualIV23IV24DistinctPracticalOrigins :
    compositeEthicalVocabulary.VirtuousPower (3 : Nat) (106 : Nat) ∧
    ¬ compositeEthicalVocabulary.VirtuousPower (3 : Nat) (5 : Nat) ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    compositePractical.livedThroughOwnPower (3 : Nat) (106 : Nat) ∧
    compositePractical.preservesThroughOwnPower (3 : Nat) (106 : Nat) ∧
    compositePractical.properUtilityBasis (3 : Nat) (106 : Nat) ∧
    ¬ compositePractical.reasonDirects (3 : Nat) (5 : Nat) := by
  have seen := compositeActualII45ToII47DivineAspect.2.2.2.1
  have seenPassive := compositeActualII22ProperReflection.1
  have notAdequate : ¬ featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 8) :=
    fun a => (compositeAdequacyIffNotFragmentary (Sum.inl 8)).mp a (.inr rfl)
  have act := compositePracticalAgency.IV23 (3 : Nat) (106 : Nat) (Sum.inr 4) rfl trivial seen compositeCommonInputRealizesAction
  have passive := compositePracticalAgency.IV23 (3 : Nat) (5 : Nat) (Sum.inl 8) rfl trivial seenPassive compositeFragmentaryInputRealizesPassion
  have good := (compositePracticalAgency.IV24FromIdea (3 : Nat) (106 : Nat) (Sum.inr 4) rfl
    (taggedFinite 3 (by decide)) seen compositeCommonInputRealizesAction).mp compositeCommonSeedAdequate
  have stillPassive := compositeActualIII01III03ScopedOrigins.2.1
  exact ⟨act.2 compositeCommonSeedAdequate,passive.1 notAdequate,good.1,good.2.1,good.2.2.1,good.2.2.2,
    fun bad => stillPassive.2.2 bad.2.2.2⟩

/-- Reindex the practical vocabulary along the explicit IV.8
obstruction and warrant. The agency and persistence profiles remain
unchanged. -/
def compositePracticalForEvaluation (block warrant : Prop) :
    EthicaPartIV.PracticalEssence (compositeScopedEthicalVocabulary block warrant) compositeConatus where
  judgedGood := compositePractical.judgedGood
  judgedBad := (compositeScopedEthicalVocabulary block warrant).Bad
  seeksByOwnLaws := compositePractical.seeksByOwnLaws
  avoidsByOwnLaws h x _ := (compositeScopedEthicalVocabulary block warrant).Bad h x
  desiresLivingWell := compositePractical.desiresLivingWell
  desiresActualLife := compositePractical.desiresActualLife
  priorInConception := compositePractical.priorInConception
  properUtilityBasis := compositePractical.properUtilityBasis
  reasonDirects := compositePractical.reasonDirects
  livedThroughOwnPower := compositePractical.livedThroughOwnPower
  preservesThroughOwnPower := compositePractical.preservesThroughOwnPower
  preservativeCapacity := compositePractical.preservativeCapacity
  virtueDegree := compositePractical.virtueDegree
  neglectsPreservation := compositePractical.neglectsPreservation
  impotentInPreservation := compositePractical.impotentInPreservation

def compositeVirtueWithEvaluation (block warrant : Prop) : EthicaClosed.ThroughIVVirtue where
  toThroughIIIPersistence := compositeThroughIIIPersistence
  evaluation := compositeScopedEthicalVocabulary block warrant
  practical := compositePracticalForEvaluation block warrant
  practicalLaws := by
    constructor <;> first
    | exact compositePracticalLaws.b20VirtueOrderPreservesCapacityOrder
    | exact compositePracticalLaws.b20NeglectShowsImpotence
    | exact compositePracticalLaws.b21DesiringWellExpressesActualEssence
    | exact compositePracticalLaws.b21SameEndInPersistentEffort
    | exact compositePracticalLaws.b22EssenceCannotPrecedeItself
    | exact compositePracticalLaws.b22VirtueUsesThisEssence
    | exact compositePracticalLaws.b22PriorityWouldTransferToSameEssence
    | exact compositePracticalLaws.b22cVirtueIsAnInstanceOfLivingWell
    | exact compositePracticalLaws.b22cLivingDesireSuppliesUtilityBasis
    | exact compositePracticalLaws.b23PartialEffectNotThroughOwnLaws
    | exact compositePracticalLaws.b23AdequateAgencySatisfiesOwnLaws
    | exact compositePracticalLaws.b24VirtueGivesAgency
    | exact compositePracticalLaws.b24AdequateProximateOriginIsRational
    | exact compositePracticalLaws.b24ThisAgencyCountsAsLivingAndPreservation
    | exact compositePracticalLaws.b24RationalOriginSufficesForThisEffect

def compositeAgencyWithEvaluation (block warrant : Prop) : EthicaClosed.ThroughIVAgency where
  toThroughIVVirtue := compositeVirtueWithEvaluation block warrant
  agency := compositeScopedAgency
  individuals := compositeC.humanOrigin
  constitution := compositeC.constitution
  mentalPart := compositeC.partInIntellect

def compositeEvaluationTarget (h : Nat) (i : IdeaCoordinate) (x : Nat) : Prop :=
  h = 3 ∧ i = Sum.inr 6 ∧ x = 4

private theorem compositeActual106Persists : compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) :=
  ⟨(by decide : (3 : Nat) ≠ 0),compositeActualIII01III03ScopedOrigins.1.1⟩

def compositeUnderstanding (block warrant : Prop) :
    EthicaPartIV.Understanding (compositeScopedEthicalVocabulary block warrant)
      compositeConatus (compositePracticalForEvaluation block warrant) where
  aimsUltimatelyOutside h e (x : Nat) := x ≠ h ∧ ¬ compositeConatus.effectOfActualEssence h e
  externalMeans (h x : Nat) := h = 3 ∧ x = 120 ∧
    compositeMotion.jointlyDeterminesEffect (4 : Nat) x true
  understandsIn h i := featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
    featureConceptualEdgeEpisode.AdequateIdea i
  contributesToUnderstanding (h x : Nat) := h = 3 ∧ x = 4
  impedesUnderstanding (h x : Nat) := compositePracticalObstruction h x 4 ∧ block ∧ warrant
  rationallyJudgesUseful := (compositeScopedEthicalVocabulary block warrant).Good
  evaluatesTarget := compositeEvaluationTarget
  treatsAsUsefulInThisEffort := compositeEvaluationTarget
  b25ForeignEndWouldNotIssueFromSameEssence _ _ _ _ _ external := external.2
  b26AdequateDerivationIsUnderstanding _ _ perceived adequate := ⟨perceived,adequate⟩
  b26RationalUsefulnessBelongsToSomePreservativeEffort := by
    intro h x good
    rcases good.1.1 with ⟨rfl,rfl⟩
    exact ⟨Sum.inr 6,(106 : Nat),compositeActualII39II40CommonNotion.2.2,
      ⟨rfl,rfl,rfl⟩,compositeActual106Persists,compositeActual106Persists⟩
  b26InThisScopeNotContributingWouldMakeItAnUltimateEnd _ _ _ _ _ scope _ denied :=
    (denied ⟨scope.1,scope.2.2⟩).elim
  b27GoodCertifiedByAdequateEvaluation := by
    intro h x good
    rcases good.1.1 with ⟨rfl,rfl⟩
    have actualIdea := compositeActualII39II40CommonNotion.2.2
    exact ⟨Sum.inr 6,actualIdea.1,compositeActualII41II42DistinctRoutes.2.2.2.1,actualIdea.2,⟨rfl,rfl,rfl⟩⟩
  b27GoodEvaluationPreservesSameTarget _ _ _ good _ _ := good
  b27ObstructionInheritedOnlyForSpecifiedBenefit _ _ _ _ warranted contributes := by
    have same := contributes.2
    exact same ▸ warranted

theorem compositeActualIV25IV26ExternalMeansAndSameReasonedEffort :
    let U := compositeUnderstanding True True
    U.externalMeans (3 : Nat) (120 : Nat) ∧
    ¬ U.aimsUltimatelyOutside (3 : Nat) (106 : Nat) (120 : Nat) ∧
    ¬ U.contributesToUnderstanding (3 : Nat) (120 : Nat) ∧
    U.contributesToUnderstanding (3 : Nat) (4 : Nat) ∧
    U.understandsIn (3 : Nat) (Sum.inr 6) ∧
    compositePractical.reasonDirects (3 : Nat) (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6)) := by
  let V := compositeVirtueWithEvaluation True True
  let U := compositeUnderstanding True True
  let finite := taggedFinite 3 (by decide)
  have noEnd := V.IV25 U (3 : Nat) (106 : Nat) (120 : Nat) finite
    compositeActual106Persists compositeActual106Persists
  have good := V.IV26 U (3 : Nat) (4 : Nat) finite compositeActualOwnBodyHelpful
  have result := compositeC.II40 compositeActualDerivation (3 : Nat) [Sum.inr 4] (Sum.inr 6) rfl trivial
    compositeActualII40AndIII01Scope.1 (fun p mem => (List.mem_singleton.mp mem).symm ▸
      ⟨compositeActualII45ToII47DivineAspect.2.2.2.1,compositeCommonSeedAdequate⟩)
  exact ⟨⟨rfl,rfl,compositeOperation120.bodily.1⟩,noEnd,
    fun wrong => (by decide : (120 : Nat) ≠ 4) wrong.2,good,
    U.b26AdequateDerivationIsUnderstanding (3 : Nat) (Sum.inr 6) result.1 result.2,
    ⟨rfl,compositeActualII40AndIII01Scope.2.1⟩⟩

theorem compositeActualIV27KnownObstructionDoesNotEraseAllUnderstanding :
    let U := compositeUnderstanding True True
    U.contributesToUnderstanding (3 : Nat) (4 : Nat) ∧
    U.impedesUnderstanding (3 : Nat) (108 : Nat) ∧
    U.understandsIn (3 : Nat) (Sum.inr 6) ∧
    ¬ (compositeUnderstanding True False).impedesUnderstanding (3 : Nat) (108 : Nat) ∧
    ¬ U.impedesUnderstanding (3 : Nat) (120 : Nat) := by
  let U := compositeUnderstanding True True
  have nongod : ∀ g, featureConceptualEdgeBase.God g → (3 : Nat) ≠ g :=
    fun _ god eq => (by decide : (3 : Nat) ≠ 0) (eq.trans god.1.1)
  let check := EthicaPartIV.Extended.IV27 featureExtendedI compositeC.toThroughII.II U compositeConatusLaws
    (3 : Nat)
  have harmful := (compositeActualIV08ScopedObstruction True True).2.1.mpr ⟨trivial,trivial⟩
  exact ⟨(check (4 : Nat) trivial nongod).1 compositeActualOwnBodyHelpful,
    (check (108 : Nat) trivial nongod).2 harmful,
    compositeActualIV25IV26ExternalMeansAndSameReasonedEffort.2.2.2.2.1,
    fun no => no.2.2,fun h => (by decide : (120 : Nat) ≠ 108) h.1.2.1⟩

/-- The good certified for this evaluation is body 4. Knowing a
common divine feature and the dependence of actual things on God
does not supply the distinctly typed highest-good premise. -/
theorem compositeIV28DependenceWithoutGoodOfGodTaggedIdea :
    featureConceptualEdgeBase.InGod (0 : Nat) (120 : Nat) ∧
    compositeNotion.isIdeaOfFeature (Sum.inr 4) (4 : Nat) ∧
    ¬ ∃ i, featureConceptualEdgeBase.ideatum i = .existence (0 : Nat) ∧
      (compositeScopedEthicalVocabulary True True).Good (3 : Nat) (featureConceptualEdgeEpisode.ideaMode i) := by
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  obtain ⟨g,there,_,holds,_⟩ := EthicaPartI.Extended.I15 featureExtendedI
  have same : g = (0 : Nat) := there.1.1
  subst g
  refine ⟨(holds (120 : Nat) trivial).1,compositeActualII39II40CommonNotion.2.1,?_⟩
  rintro ⟨i,tag,good⟩
  have exactI := existenceTag i 0 tag
  subst i
  have impossible := good.1.1.2
  exact (by decide : occurrenceMode (Sum.inl 0) ≠ 4) impossible

/-- II.6 prohibits rewriting a real bodily usefulness relation
as formal determination of the human mind's existence by extension.
This prevents instantiating the unqualified agreement package over
the existing Good predicate; it does not prohibit IV.29 at a respect. -/
theorem compositeIV29HumanLevelAgreementInterfaceObstructed :
    compositeEthicalVocabulary.Good (3 : Nat) (4 : Nat) ∧
    featureConceptualEdgeBase.causes (108 : Nat) (.operation (4 : Nat) false) ∧
    ¬ Nonempty (EthicaPartIV.Agreement compositeEthicalVocabulary compositeConatus) := by
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have excludes := ((compositeC.toThroughII.II06 (0 : Nat) (3 : Nat) (2 : Nat) hg trivial
    (featureExplicitNonDivineMode 3 (by decide)) rfl ⟨by decide,rfl⟩).2.1
      (1 : Nat) (by change (1 : Nat) ≠ 2; decide))
  refine ⟨compositeActualOwnBodyHelpful,compositeActualIV07ScopedCountermeasure.1,?_⟩
  rintro ⟨L⟩
  obtain ⟨o,_,effect⟩ := L.b29EvaluationRequiresAnActualPowerChange (3 : Nat) (4 : Nat)
    (.inl compositeActualOwnBodyHelpful)
  exact excludes (L.b29PowerChangeUsesSameFormalAttribute (0 : Nat) (3 : Nat) (4 : Nat) (1 : Nat) o
     hg ⟨by decide,rfl⟩ effect)

/-- A shared feature of the two extended body bearers is compatible
with a separately warranted obstruction on the human/body episode.
This does not classify the obstruction AS common bodily nature. -/
theorem compositeIV30CommonFeatureWithoutInternalHarm :
    compositeCommon.hasFeature (4 : Nat) (4 : Nat) ∧
    compositeCommon.hasFeature (4 : Nat) (108 : Nat) ∧
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    ¬ compositeConatus.remainsWithin (108 : Nat) (4 : Nat) ∧
    ¬ compositeConatus.destroys (108 : Nat) (4 : Nat) := by
  refine ⟨compositeSharedBodyFeature.1 (4 : Nat) featureOwnBody,
    compositeSharedBodyFeature.1 (108 : Nat) (compositeBodyAt 108 (by decide) rfl),
    (compositeActualIV08ScopedObstruction True True).2.1.mpr ⟨trivial,trivial⟩, ?_, fun kill => kill.2.1 rfl⟩
  rintro (same | part)
  · exact (by decide : (108 : Nat) ≠ 4) same
  · rcases part.2 with eq | eq <;> contradiction

/-- The exact effect of passivity cannot be the operative ground of
agreement: shared subject or conceptual vocabulary remains intact. -/
theorem compositeActualIV32SamePersonPassiveNotSameGround :
    compositeAffect.Suffers (3 : Nat) (5 : Nat) ∧
    ¬ compositeConatus.effectOfPersistence (3 : Nat) (5 : Nat) ∧
    compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    compositeCommon.hasFeature (4 : Nat) (108 : Nat) ∧
    compositeCommon.hasFeature (4 : Nat) (120 : Nat) := by
  have passive := compositeActualIII01III03ScopedOrigins.2.1
  have persistence := (compositeThroughIIIPersistence.III07 (3 : Nat) (taggedFinite 3 (by decide))).1
  exact ⟨passive,fun same => passive.2.2 ((persistence (5 : Nat)).mpr same),
    compositeActual106Persists,
    compositeSharedBodyFeature.1 (108 : Nat) (compositeBodyAt 108 (by decide) rfl),
    compositeSharedBodyFeature.1 (120 : Nat) (compositeBodyAt 120 (by decide) rfl)⟩

def compositeOldCircumstance :
    EthicaClosed.ThroughIIIEmbodied.RecurrenceOfCircumstance compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution (3 : Nat) (4 : Nat) (120 : Nat) (108 : Nat) true where
  u := false
  first := true
  second := false
  cueResponse := (50 : Nat)
  targetResponse := (51 : Nat)
  body := compositeBodyAt 108 (by decide) rfl
  different := by change (108 : Nat) ≠ 120; decide
  ordered := .inl rfl
  left := ⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩
  right := ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩
  cx := .inl ⟨rfl,.inl rfl⟩
  cy := .inr ⟨rfl,.inl rfl⟩
  hx := ⟨rfl,.inl rfl⟩
  hy := ⟨rfl,.inr (.inl ⟨rfl,.inl rfl⟩)⟩
  current := ⟨rfl,.inl rfl⟩
  replay := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  allowed := fun no => no
  source := .inl ⟨rfl,rfl⟩
  neutral := rfl
  indirect := compositeActualIII14III15RecalledJoy.2.2
  joyful := rfl

/-- A plan to restore is added as an independent option at the later
time. It asserts neither current existence nor successful restoration. -/
def compositeRestorationAim :
    EthicaClosed.ThroughIIIEmbodied.PresentedPracticalAim compositeEmbodied compositeAffectionLayer
      compositePresentedPower compositePresentedEffort where
  sameResultAvailable (h e : Nat) (t : Bool) := h = 3 ∧ e = 120 ∧ t = true
  aimsToProduce h e t :=
    h = (3 : Nat) ∧ e = (120 : Nat) ∧ t = true ∧ compositePresentedEffort.tendsTowardImage h e t
  tendingTowardsAvailableResultSuppliesAim _ _ _ tends option := ⟨option.1,option.2.1,option.2.2,tends⟩

theorem compositeActualIII36RecursWithPracticalAimNotRestoration :
    compositeRestorationAim.aimsToProduce (3 : Nat) (120 : Nat) true ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (120 : Nat) ∧
    (∃ x, compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) x true .joy ∧ compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) x true ∧
      ¬ compositeAffectiveRecall.efficientSource (120 : Nat) x) ∧
    ¬ compositeImagination.returnedFromTrace (4 : Nat) (108 : Nat) true := by
  let episode : EthicaClosed.ThroughIIIEmbodied.PresentImageEpisode compositeEmbodied compositeAffectionLayer
      (3 : Nat) (4 : Nat) (120 : Nat) true :=
    ⟨true,compositeBodyAt 120 (by decide) rfl,compositeOperation120.bodily,fun z => z⟩
  have consequence := compositeEmbodied.III36PresentedCircumstance compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates compositeRestorationAim
    compositeAssociation (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) (108 : Nat) true rfl (taggedFinite 3 (by decide))
    (mixedGodAt (O := Bool)) compositeOperation120.own compositeOldCircumstance episode ⟨rfl,rfl,rfl⟩
  exact ⟨consequence.1,compositeActualDelayedTraceAndAssociation.2.1,consequence.2,
    fun returned => (by decide : (108 : Nat) ≠ 120) returned.2.1⟩

def compositeSaturatedEffort (d : Nat) : Nat := min d 1

/-- The two response functions are independent semantic choices for
the same anchor: grief 52 about 108. They are not measurements of it. -/
theorem compositeIII37SameGriefAnchorEitherStrictOrSaturated :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (52 : Nat) true .sadness ∧
    compositeAffectiveRecall.efficientSource (108 : Nat) (52 : Nat) ∧
    (1 : Nat) < 2 ∧ compositeSaturatedEffort 1 = compositeSaturatedEffort 2 ∧
    ((1 : Nat) + 1) < (2 + 1) := by
  have grief := compositeActualIII19III20OneImageTwoResponseTokens.2.1
  exact ⟨grief,.inr ⟨rfl,rfl⟩,by decide,rfl,
    EthicaClosed.ThroughIIIEmbodied.III37 (fun (g : Nat) => g) (fun (d : Nat) => d+1)
      (fun _ _ h => h) (fun _ _ h => Nat.add_lt_add_right h 1) (by decide : (1 : Nat) < 2)⟩

def compositeAdditiveReversal :
    EthicaClosed.ThroughIIIEmbodied.ReversalComparison Nat Nat Nat Nat Nat where
  priorEffort := id
  thwartedSadness := id
  combine := Nat.add
  noPrior := 0
  priorEffortStrict _ _ h := h
  thwartingStrict _ _ h := h
  combinesSameCauseStrictly z _ _ h := Nat.add_lt_add_left h z

theorem compositeIII38SameCauseAllowsDifferentCombinationLaws :
    compositeAffectiveRecall.efficientSource (108 : Nat) (52 : Nat) ∧
    (max (2 : Nat) 0 = max 2 1) ∧
    compositeAdditiveReversal.outcome 2 0 < compositeAdditiveReversal.outcome 2 1 :=
  ⟨compositeIII37SameGriefAnchorEitherStrictOrSaturated.2.1,rfl,
    EthicaClosed.ThroughIIIEmbodied.III38AboveBaseline compositeAdditiveReversal 2 1 (by decide)⟩

theorem compositeIII39RankedWithholdingNotActualAction
    (withholdingViewedAsAvailable : Prop) (viewedAsAvailable : withholdingViewedAsAvailable) :
    compositeEarlierReview.aimsAtAct (3 : Nat) (105 : Nat) false ∧
    (withholdingViewedAsAvailable ∧ ((1 : Nat) + 1) < (2 + 1)) ∧
    ¬ compositeAffect.Acts (3 : Nat) (105 : Nat) :=
  ⟨compositeActualIII29AimForReviewedActNotAction.1,
    EthicaClosed.ThroughIIIEmbodied.III39 (fun (x : Nat) => x) (fun (d : Nat) => d+1)
      (fun _ _ h => h) (fun _ _ h => Nat.add_lt_add_right h 1) 1 2
      withholdingViewedAsAvailable viewedAsAvailable (by decide),
    compositeActualIII29AimForReviewedActNotAction.2.1⟩

theorem compositeIII40CannotInferOtherAsRemainingCause :
    ¬ compositeEarlierSelfAssessment.seesSelfAsCause (3 : Nat) (106 : Nat) (52 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) (52 : Nat) true :=
  ⟨fun h => (by decide : (52 : Nat) ≠ 51) h.2.2.1,
    compositeActualIII19III20OneImageTwoResponseTokens.2.1,
    compositeActualIII22III24SameAttributedThirdParty.2.2.2⟩

def compositeEarlierDirectedFavor :
    EthicaClosed.ThroughIIIEmbodied.EarlierDirectedFavor compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositeEarlierImitation where
  depictsLoveForObserver (h : Nat) i (e : Nat) (t : Bool) :=
    h = 3 ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ e = 108 ∧ t = false
  seesOwnCausation (h e : Nat) (t : Bool) := h = 3 ∧ e = 108 ∧ t = true
  attributesOnThisDepiction _ _ _ _ _ _ _ shown _ linked feels :=
    .inl ⟨.inr shown.2.2.1,linked.2.2.2.1,feels.1⟩

theorem compositeActualIII41FavorAscribedToItsDepictedSubject :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) false .joy ∧
    ¬ compositeEarlierDirectedFavor.seesOwnCausation (3 : Nat) (108 : Nat) false ∧
    ¬ compositeAffectiveRecall.efficientSource (108 : Nat) (51 : Nat) := by
  have study : compositeImagination.affectAt (4 : Nat) (108 : Nat) false false :=
    ⟨compositeOperation108.bodily.1,.inr (.inl rfl),.inl rfl⟩
  have notSelf : ¬ compositeEarlierDirectedFavor.seesOwnCausation (3 : Nat) (108 : Nat) false :=
    fun seen => Bool.noConfusion seen.2.2
  refine ⟨compositeEmbodied.III41FromEarlierFavor compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositeEarlierImitation compositeEarlierDirectedFavor
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (110 : Nat) false false rfl trivial (mixedGodAt (O := Bool))
    compositeOperation108.own (compositeBodyAt 108 (by decide) rfl) study (fun z => z) ⟨rfl,rfl,rfl,study.1⟩
    (compositeNoStrictlyEarlierStageInRecordedModel 3 108)
    (fun _ rep _ => ⟨⟨rfl,rep.1,rfl,rfl,rfl,rfl⟩,⟨rfl,rep.1,rfl,rfl⟩⟩) notSelf,
    notSelf,?_⟩
  rintro (old | sad)
  · exact (by decide : (108 : Nat) ≠ 120) old.1
  · exact (by decide : (51 : Nat) ≠ 52) sad.2

def compositePresentedGratitude :
    EthicaClosed.ThroughIIIEmbodied.PresentedExpectedResponse compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositePresentedPower compositePresentedEffort
      compositePresentedFates where
  gaveBenefit (h e g : Nat) (t : Bool) motive := h = 3 ∧ e = 120 ∧ g = 106 ∧ t = true ∧
    motive = EthicaClosed.ThroughIIIEmbodied.GiftMotive.love
  expectsThanks (h e g z : Nat) (t : Bool) := h = 3 ∧ e = 120 ∧ g = 106 ∧ z = 108 ∧ t = true
  takesThisThanksAsMissing (h e g z x : Nat) (t : Bool) :=
    h = 3 ∧ e = 120 ∧ g = 106 ∧ z = 108 ∧ x = 52 ∧ t = true
  expectedThanksIsLovedImage := by
    intro h e g z t _ _ expects
    rcases expects with ⟨hh,_,_,hz,ht⟩
    subst h; subst z; subst t
    exact compositeActualIII17SameObjectOpposedOrientations.1
  disappointmentExcludesSameImage := by
    intro h e g z x t _ judges
    rcases judges with ⟨hh,_,_,hz,hx,ht⟩
    subst h; subst z; subst x; subst t
    exact ⟨compositeActualIII19III20OneImageTwoResponseTokens.1,rfl,
      compositeActualIII19III20OneImageTwoResponseTokens.2.1.1⟩

theorem compositeActualIII42ExpectedResponseNotRecipientOrGift :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositePresentedGratitude.expectsThanks (3 : Nat) (120 : Nat) (106 : Nat) (120 : Nat) true ∧
    ¬ compositePresentedGratitude.expectsThanks (3 : Nat) (120 : Nat) (106 : Nat) (106 : Nat) true := by
  let episode : EthicaClosed.ThroughIIIEmbodied.PresentImageEpisode compositeEmbodied compositeAffectionLayer
      (3 : Nat) (4 : Nat) (108 : Nat) true :=
    ⟨false,compositeBodyAt 108 (by decide) rfl,compositeOperation108.bodily,fun z => z⟩
  exact ⟨compositeEmbodied.III42Presented compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    compositePresentedPower compositePresentedEffort compositePresentedFates compositePresentedGratitude
    (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) (106 : Nat) (108 : Nat) (52 : Nat) true .love
    rfl (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool)) compositeOperation108.own episode
    ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun wrong => (by decide : (120 : Nat) ≠ 108) wrong.2.2.2.1,
    fun wrong => (by decide : (106 : Nat) ≠ 108) wrong.2.2.2.1⟩

theorem compositeIII43TwoDistinctSadnessTokensUnavailable :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .sadness ∧
    ¬ ∃ x y, x ≠ y ∧
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) x true .sadness ∧
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) y true .sadness := by
  refine ⟨compositeActualIII17SameObjectOpposedOrientations.2.1,?_⟩
  rintro ⟨x,y,different,left,right⟩
  exact different ((compositeOnlySadnessToken 3 x true left).trans (compositeOnlySadnessToken 3 y true right).symm)

theorem compositeNoSadnessAtEarlierRecord (h x : Nat) :
    ¬ compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution h x false .sadness := by
  intro felt
  have exactX := compositeOnlySadnessToken h x false felt
  subst x
  rcases felt.1.2 with n | (j | s)
  · exact (by decide : (52 : Nat) ≠ 50) n
  · exact (by decide : (52 : Nat) ≠ 51) j.1
  · exact Bool.noConfusion s.2

theorem compositeIII44NoOrderedHateToLoveTransition :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .joy ∧
    ¬ ∃ s t, featureConceptualEdgeEpisode.timeNoLater s t ∧ s ≠ t ∧
      compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (3 : Nat) (108 : Nat) s .sadness := by
  refine ⟨compositeActualIII17SameObjectOpposedOrientations.1,?_⟩
  rintro ⟨s,t,ordered,distinct,x,felt,_⟩
  cases s with
  | false => exact compositeNoSadnessAtEarlierRecord 3 x felt
  | true =>
    cases t with
    | false => change true = false ∨ false = true at ordered
               exact ordered.elim Bool.noConfusion Bool.noConfusion
    | true => exact distinct rfl

theorem compositeIII45CopiedSadnessDoesNotIdentifyRival :
    compositeSocialPresentation.depictsSadness .protect (3 : Nat) (108 : Nat) (52 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositeSocialPresentation.depictsThroughCause (3 : Nat) (108 : Nat) (52 : Nat) (120 : Nat) true := by
  refine ⟨compositeActualIII21III23SocialDirectionInOneImage.2.2.2.2.1,
    compositeActualIII21III23SocialDirectionInOneImage.2.1,?_⟩
  intro cause
  rcases cause.2.2.2 with joy | sad
  · exact (by decide : (52 : Nat) ≠ 51) joy.2
  · exact (by decide : (120 : Nat) ≠ 108) sad.1

def compositeGroupCue :
    EthicaClosed.ThroughIIIEmbodied.UniversalLabeling compositeEmbodied compositeAffectionLayer compositeAffectiveRecall where
  representedAsMember (e f : Nat) := f = 53 ∧ (e = 120 ∨ e = 108)
  b46LabelIsCue := by
    intro e f grouped
    rcases grouped.2 with at120 | at108
    · exact .inl ⟨at120,.inr grouped.1⟩
    · exact .inr ⟨at108,.inr grouped.1⟩

theorem compositeActualIII46LabelTransfersAttributionNotCause :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (120 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .joy ∧
    ¬ compositeAffectiveRecall.efficientSource (53 : Nat) (51 : Nat) := by
  have notCause : ¬ compositeAffectiveRecall.efficientSource (53 : Nat) (51 : Nat) := by
    rintro (first | second)
    · exact (by decide : (53 : Nat) ≠ 120) first.1
    · exact (by decide : (53 : Nat) ≠ 108) second.1
  have moves := compositeEmbodied.III46 compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    compositeGroupCue (3 : Nat) (120 : Nat) (53 : Nat) (51 : Nat) true .joy
    ⟨rfl,.inl rfl⟩ compositeActualIII21III23SocialDirectionInOneImage.1
    compositeActualIII14III15RecalledJoy.2.1 notCause
  exact ⟨moves.1,moves.2 (108 : Nat) ⟨rfl,.inr rfl⟩ compositeActualRecalled108IsAnImage,notCause⟩

theorem compositeIII47TwoDirectionsDistinctNotProofOfImitation :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (51 : Nat) true .joy ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (52 : Nat) true .sadness ∧
    (51 : Nat) ≠ 52 ∧
    ¬ compositeEmbodied.NoEarlierLoveOrHate compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true := by
  refine ⟨compositeActualIII21III23SocialDirectionInOneImage.1,
    compositeActualIII21III23SocialDirectionInOneImage.2.1,by decide,?_⟩
  intro assumes
  exact (assumes false (.inl rfl) (fun eq => Bool.noConfusion eq)).1
    compositeActualIII41FavorAscribedToItsDepictedSubject.1

def compositeOriginalAttributionOrder :
    EthicaClosed.ThroughIIIEmbodied.AttributionOrder compositeEmbodied Nat where
  charge _ e _ _ := compositeAttentionCharge .narrow e
  toward _ _ _ _ magnitude := magnitude
  b48LowerChargeLowersTargetAffect _ _ _ _ _ _ less := less

theorem compositeActualIII48ReallocationKeepsSameJoy :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (51 : Nat) true .joy ∧
    compositeOriginalAttributionOrder.toward (3 : Nat) (120 : Nat) (51 : Nat) true (compositeAttentionCharge .broad 120) <
      compositeOriginalAttributionOrder.toward (3 : Nat) (120 : Nat) (51 : Nat) true
        (compositeOriginalAttributionOrder.charge (3 : Nat) (120 : Nat) (51 : Nat) true) :=
  compositeEmbodied.III48Partial compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    compositeOriginalAttributionOrder (3 : Nat) (120 : Nat) (51 : Nat) true .joy
    (compositeAttentionCharge .broad 120) compositeActualV09SameJoyUnderRedistributedAttention.2.1
    compositeActualV09SameJoyUnderRedistributedAttention.2.2.2.2


/-- A two-description reading of the same actual response. The strict
comparison depends on reallocation, not on the name of the description. -/
def compositeImaginedCausation :
    EthicaClosed.ThroughIIIEmbodied.ImaginedCausation compositeEmbodied Nat compositeOriginalAttributionOrder where
  imaginedFree (h e x : Nat) (t : Bool) := h = 3 ∧ e = 120 ∧ x = 51 ∧ t = true
  imaginedDetermined (h e x : Nat) (t : Bool) := h = 3 ∧ e = 120 ∧ x = 51 ∧ t = true
  determinedCharge _ e _ _ := compositeAttentionCharge .broad e
  b49OtherCausesDiminishCharge := by
    rintro h e x t ⟨_,rfl,_,_⟩ _
    change compositeAttentionCharge .broad 120 < compositeAttentionCharge .narrow 120
    decide

theorem compositeActualIII49TwoDescriptionsOneJoy :
    compositeOriginalAttributionOrder.toward (3 : Nat) (120 : Nat) (51 : Nat) true
      (compositeImaginedCausation.determinedCharge (3 : Nat) (120 : Nat) (51 : Nat) true) <
    compositeOriginalAttributionOrder.toward (3 : Nat) (120 : Nat) (51 : Nat) true
      (compositeOriginalAttributionOrder.charge (3 : Nat) (120 : Nat) (51 : Nat) true) :=
  compositeEmbodied.III49 compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    compositeOriginalAttributionOrder compositeImaginedCausation (3 : Nat) (120 : Nat) (51 : Nat) true .joy
    compositeActualIII48ReallocationKeepsSameJoy.1 ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩

/-- The actual III.15 cue survives the change of outcome uncertainty
without changing the temporal reference or isolated operation. -/
theorem compositeActualIII50SameCueNotNecessarilyHope :
    compositeAttribution.elicited (3 : Nat) (120 : Nat) (51 : Nat) true ∧
    ¬ compositeAffectiveRecall.efficientSource (120 : Nat) (51 : Nat) ∧
    ∃ a b : CompositeDatedView compositeOperation120,
      a.reference = .future ∧ b.reference = .future ∧
      a.isolatedOperation = b.isolatedOperation ∧ a.unresolved ∧ ¬ b.unresolved := by
  let a : CompositeDatedView compositeOperation120 := ⟨.future,true,rfl,True⟩
  let b : CompositeDatedView compositeOperation120 := ⟨.future,true,rfl,False⟩
  exact ⟨compositeActualIII14III15RecalledJoy.2.1,compositeActualIII14III15RecalledJoy.2.2,
    a,b,rfl,rfl,rfl,trivial,id⟩

/-- A genuine cardinality obstruction to the two-person comparison.
It does not refute the source's possibility claim. -/
theorem compositeIII51CarrierHasNoDistinctHumanPair :
    ¬ ∃ (h j : Nat), compositeEmbodied.N.human h ∧ compositeEmbodied.N.human j ∧ h ≠ j := by
  rintro ⟨h,j,humanH,humanJ,distinct⟩
  change h = 3 at humanH
  change j = 3 at humanJ
  exact distinct (humanH.trans humanJ.symm)

/-- On the actual recall, equal attention spans remain compatible
with the association data; shortness uses additional information. -/
theorem compositeActualIII52RecallAllowsEqualAttention :
    compositeImagination.remembersAt (3 : Nat) (108 : Nat) true ∧
    (120 : Nat) ≠ 108 ∧
    ∃ span : Nat → Nat → Bool → Nat,
      span 3 120 true = 1 ∧ span 3 108 true = 1 ∧ ¬ span 3 120 true < span 3 108 true :=
  ⟨compositeActualDelayedTraceAndAssociation.2.2.2.2,by decide,fun _ _ _ => 1,rfl,rfl,by decide⟩

/-- The same composite subject knows itself through bodily
affections. A strict order on joy tokens cannot compare two
distinct strengths of the sole joy token at the one fixed time. -/
theorem compositeIII53SelfKnowledgeNoStrictJoyTokenPair
    (stronger : Nat → Nat → Prop) (strict : ∀ z, ¬ stronger z z) :
    compositeSelfKnowledge.knowsSelf (3 : Nat) ∧
    ¬ ∃ x y,
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) x true .joy ∧
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) y true .joy ∧
      stronger y x := by
  refine ⟨compositeActualII23MediatedSelf.1,?_⟩
  rintro ⟨x,y,joyX,joyY,more⟩
  have ex := compositeOnlyJoyToken 3 x true joyX
  have ey := compositeOnlyJoyToken 3 y true joyY
  subst x; subst y
  exact strict 51 more

theorem compositeIII54OwnEffortNotAnImaginedObject :
    compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) (Sum.inl 8) true ∧
    (106 : Nat) ≠ 108 :=
  ⟨compositeActualV25IntuitiveActKeepsOwnEffort.2.2.2.1,compositeOperation108.presented,by decide⟩

/-- This sadness route is actually tied to disappointed thanks.
It does not provide a blocking relation on any particular
prior effort from the subject's own nature. -/
theorem compositeIII55RepresentedDisappointmentNotOwnAct :
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (52 : Nat) true .sadness ∧
    (106 : Nat) ≠ 52 :=
  ⟨compositeActualIII01III03ScopedOrigins.1,
   compositeActualIII42ExpectedResponseNotRecipientOrGift.1,by decide⟩

/-- A target-sensitive attribution relation need not retain the
identity of its target in the response. This is not a count of
all affect species in the model. -/
theorem compositeIII56TwoTargetsShareAResponse :
    ∃ e d x : Nat, e ≠ d ∧
      compositeAffectiveRecall.attributesExternally (3 : Nat) e x true ∧
      compositeAffectiveRecall.attributesExternally (3 : Nat) d x true ∧
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) x true .joy := by
  have a := compositeActualIII46LabelTransfersAttributionNotCause
  obtain ⟨x,joyX,atX⟩ := a.1
  obtain ⟨y,joyY,atY⟩ := a.2.1
  have eq := (compositeOnlyJoyToken 3 x true joyX).trans (compositeOnlyJoyToken 3 y true joyY).symm
  subst y
  exact ⟨120,108,x,by decide,atX,atY,joyX⟩

theorem compositeIII57OpposedFeelingsNeedNotHaveDistinctBearers :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (51 : Nat) true .joy ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (52 : Nat) true .sadness ∧
    (51 : Nat) ≠ 52 ∧
    ¬ ∃ (h j : Nat), compositeEmbodied.N.human h ∧ compositeEmbodied.N.human j ∧ h ≠ j :=
  ⟨compositeIII47TwoDirectionsDistinctNotProofOfImitation.1,
   compositeIII47TwoDirectionsDistinctNotProofOfImitation.2.1,by decide,
   compositeIII51CarrierHasNoDistinctHumanPair⟩

theorem compositeIII58AdequateActNotExistingJoyOrDesire :
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    ¬ compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (106 : Nat) true .joy ∧
    ¬ compositeAffectiveRecall.Desire (3 : Nat) (106 : Nat) true := by
  refine ⟨compositeActualIII01III03ScopedOrigins.1,?_,?_⟩
  · intro felt
    exact (by decide : (106 : Nat) ≠ 51) (compositeOnlyJoyToken 3 106 true felt)
  · intro desires
    exact (by decide : (106 : Nat) ≠ 120) desires.1.1

theorem compositeIII59CannotIdentifySadnessAndPassiveWitness :
    compositeAffect.Suffers (3 : Nat) (5 : Nat) ∧
    ¬ compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (5 : Nat) true .sadness ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (52 : Nat) true .sadness := by
  refine ⟨compositeActualIII01III03ScopedOrigins.2.1,?_,
    compositeActualIII42ExpectedResponseNotRecipientOrGift.1⟩
  intro sad
  exact (by decide : (5 : Nat) ≠ 52) (compositeOnlySadnessToken 3 5 true sad)

theorem compositeIV33PassiveAndSharedFeatureWithoutSecondHuman :
    compositeAffect.Suffers (3 : Nat) (5 : Nat) ∧
    compositeCommon.hasFeature (4 : Nat) (108 : Nat) ∧
    compositeCommon.hasFeature (4 : Nat) (120 : Nat) ∧
    ¬ ∃ (h j : Nat), compositeEmbodied.N.human h ∧ compositeEmbodied.N.human j ∧ h ≠ j :=
  ⟨compositeActualIV32SamePersonPassiveNotSameGround.1,
   compositeActualIV32SamePersonPassiveNotSameGround.2.2.2.1,
   compositeActualIV32SamePersonPassiveNotSameGround.2.2.2.2,
   compositeIII51CarrierHasNoDistinctHumanPair⟩

theorem compositeIV34OppositionInOneOrientationEpisode :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .sadness ∧
    ¬ ∃ (h j : Nat), compositeEmbodied.N.human h ∧ compositeEmbodied.N.human j ∧ h ≠ j :=
  ⟨compositeIII17OppositionDoesNotGiveIV07Restraint.1,
    compositeIII17OppositionDoesNotGiveIV07Restraint.2.1,compositeIII51CarrierHasNoDistinctHumanPair⟩

/-- Ground the common attribute in the body that undergoes the
operation, not in the existence of the human mind. -/
theorem compositeAgreementOperativeBearerHasFormalExtension :
    featureConceptualEdgeEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    featureConceptualEdgeBase.causes (108 : Nat) (.operation (4 : Nat) false) ∧
    featureConceptualEdgeEpisode.formalCauseAsAttribute (0 : Nat) (1 : Nat) (.existence (4 : Nat)) ∧
    ¬ featureConceptualEdgeEpisode.formalCauseAsAttribute (0 : Nat) (1 : Nat) (.existence (3 : Nat)) := by
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have body := (compositeC.toThroughII.II06 (0 : Nat) (4 : Nat) (1 : Nat) hg trivial
    featureOwnBody.1 rfl ⟨by decide,rfl⟩).1
  have mind := (compositeC.toThroughII.II06 (0 : Nat) (3 : Nat) (2 : Nat) hg trivial
    (featureExplicitNonDivineMode 3 (by decide)) rfl ⟨by decide,rfl⟩).2.1
  exact ⟨compositeOperation108.own,compositeActualIV07ScopedCountermeasure.1,body,
    mind (1 : Nat) (by change (1 : Nat) ≠ 2; decide)⟩

theorem compositeIV35ActualReasonNotHumanAgreement :
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    compositeEthicalVocabulary.Good (3 : Nat) (4 : Nat) ∧
    ¬ Nonempty (EthicaPartIV.Agreement compositeEthicalVocabulary compositeConatus) :=
  ⟨compositeActualIV23IV24DistinctPracticalOrigins.2.2.1,
    compositeIV29HumanLevelAgreementInterfaceObstructed.1,
    compositeIV29HumanLevelAgreementInterfaceObstructed.2.2⟩

theorem compositeIV36CommonNotionOfBodyNotJointHighestGood :
    compositeCommon.hasFeature (4 : Nat) (108 : Nat) ∧
    compositeCommon.hasFeature (4 : Nat) (120 : Nat) ∧
    compositeNotion.isIdeaOfFeature (Sum.inr 4) (4 : Nat) ∧
    ¬ ∃ i, featureConceptualEdgeBase.ideatum i = .existence (0 : Nat) ∧
      (compositeScopedEthicalVocabulary True True).Good (3 : Nat) (featureConceptualEdgeEpisode.ideaMode i) :=
  ⟨compositeActualIV32SamePersonPassiveNotSameGround.2.2.2.1,
    compositeActualIV32SamePersonPassiveNotSameGround.2.2.2.2,
    compositeIV28DependenceWithoutGoodOfGodTaggedIdea.2.1,
    compositeIV28DependenceWithoutGoodOfGodTaggedIdea.2.2⟩

theorem compositeIV37OwnLivingDesireIsNotSecondBeneficiary :
    compositePractical.desiresLivingWell (3 : Nat) ∧
    (compositeUnderstanding True True).contributesToUnderstanding (3 : Nat) (4 : Nat) ∧
    ¬ ∃ (j : Nat), compositeEmbodied.N.human j ∧ j ≠ 3 := by
  refine ⟨compositeActualIV20IV21OneCapacityOrderAndDesire.2.2.1,
    compositeActualIV27KnownObstructionDoesNotEraseAllUnderstanding.1,?_⟩
  rintro ⟨j,human,different⟩
  change j = 3 at human
  exact different human

/-- Two available bodily operations are represented by the same
perceived idea. This face of the common model does not count
operations as two distinct perceived ideas. -/
theorem compositeIV38TwoBodilyInputsSameIdea :
    (false : Bool) ≠ true ∧
    featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) false ∧
    featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) true ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) :=
  ⟨by decide,compositeOperation108.represents,compositeOperation120.represents,compositeOperation120.accessible⟩


/-- A witnessed change at body 4 has a same-attribute cause, even
while the warrants classify that external stimulus as an obstruction.
A common attribute is not the operative agreement used by IV.30. -/
theorem compositeIV29BodilyEffectSharedWithoutAgreement :
    (∃ a, featureConceptualEdgeBase.AttributeOf a (0 : Nat) ∧
      featureConceptualEdgeEpisode.extendsAttribute a ∧
      featureConceptualEdgeBase.ofAttribute (4 : Nat) a ∧
      featureConceptualEdgeBase.ofAttribute (108 : Nat) a ∧
      featureConceptualEdgeEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
      featureConceptualEdgeEpisode.objectOccurrence (4 : Nat) false ∧
      featureConceptualEdgeBase.causes (108 : Nat) (.operation (4 : Nat) false)) ∧
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    ¬ compositeConatus.remainsWithin (108 : Nat) (4 : Nat) := by
  have episode : compositePracticalAgency.BodilyEffectWitness (3 : Nat) (4 : Nat) (108 : Nat) false :=
    ⟨compositeOperation108.own,featureOwnBody,compositeBodyAt 108 (by decide) rfl,
      rfl,compositeActualIV07ScopedCountermeasure.1⟩
  have shared := compositePracticalAgency.IV29BodilyEffectCommonAttribute
    (0 : Nat) (3 : Nat) (4 : Nat) (108 : Nat) false (mixedGodAt (O := Bool)) episode
    (.inr (.inl rfl)) (.inr (.inr ⟨by decide,by decide⟩))
  exact ⟨shared,compositeIV30CommonFeatureWithoutInternalHarm.2.2.1,
    compositeIV30CommonFeatureWithoutInternalHarm.2.2.2.1⟩

/-- An actual component's independently auditable lineage and a
configuration which retains the component's form despite exchange. -/
theorem compositeIV39ComponentReplacementKeepsItsForm :
    compositeParts.bodyPartOf (108 : Nat) (4 : Nat) ∧
    (∃ c : Nat, compositeHistory.requiredToExplain (108 : Nat) c ∧
      ¬ compositeHistory.availableInIdea (Sum.inl 4) c) ∧
    ∃ (sub : Nat) (a b : BodyOrganization featureConceptualEdgeBase compositePartHistory.Role)
      (r : compositePartHistory.Role),
      compositePartHistory.nestedPartOf sub (108 : Nat) ∧ a.occupant r = sub ∧
      b.occupant r ≠ sub ∧ Organization.SameForm a b := by
  have part : compositeParts.bodyPartOf (108 : Nat) (4 : Nat) := ⟨rfl,.inl rfl⟩
  obtain ⟨sub,a,b,r,nested,before,after,kind,union⟩ :=
    compositePartHistory.b24NestedPartCanLeaveWithoutChangeOfComponentForm (4 : Nat) (108 : Nat)
      featureOwnBody part
  exact ⟨part,compositeActualII24II25Histories.1 108 part,
    sub,a,b,r,nested,before,after,Organization.lemma4RolePreservingReplacement _ a b ⟨kind,union⟩⟩

/-- Actual facilitation by a distinct external cause is not itself
the member-relative benefit needed by the civic bridge. -/
theorem compositeIV40ExternalMeansIsNotCertifiedCivicBenefit :
    let U := compositeUnderstanding True True
    U.externalMeans (3 : Nat) (120 : Nat) ∧
    U.understandsIn (3 : Nat) (Sum.inr 6) ∧
    ¬ U.rationallyJudgesUseful (3 : Nat) (120 : Nat) := by
  dsimp
  have flows := compositeActualIV25IV26ExternalMeansAndSameReasonedEffort
  exact ⟨flows.1,flows.2.2.2.2.1,fun no => (by decide : (120 : Nat) ≠ 4) no.1.1.2⟩

theorem compositeIV41ValenceScopesKeepOwnBodyAndOccurrence :
    (compositeScopedConsciousEvaluation True True).joyAs (3 : Nat) (4 : Nat) true (Sum.inl 8) ∧
    (compositeScopedConsciousEvaluation True True).sadnessAs (3 : Nat) (4 : Nat) false (Sum.inl 8) ∧
    (compositeScopedEthicalVocabulary True True).Good (3 : Nat) (4 : Nat) ∧
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    ¬ featureConceptualEdgeBase.causes (8 : Nat) (.existence (4 : Nat)) :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,(compositeActualIV08ScopedObstruction True True).2.2.1.mpr trivial,
    compositeActualOwnBodyHelpful,(compositeActualIV08ScopedObstruction True True).2.1.mpr ⟨trivial,trivial⟩,
    compositeIII11OccurrenceIsNotOwnBodyExistenceCause.2.2⟩

/-- Record two observed operations, and a comparison roster that
retains one and includes the second. The roster is not a time axis
or a proof that the whole body is cheerful. -/
def compositeAptitudeRoster : compositePracticalAgency.BodilyAptitudeVocabulary where
  inputAt (b s : Nat) (o : Bool) :=
    b = 4 ∧ ((s = 0 ∧ o = true) ∨ s = 1) ∧
      PerceivesBodilyOperation (N := featureConceptualEdgeEpisode) (3 : Nat) b o
  outputAt _ _ _ := False
  changesFromTo _ _ _ _ := False

theorem compositeIV42ActualOperationsPermitNonreversibleRoster :
    compositePracticalAgency.Broadens compositeAptitudeRoster (4 : Nat) (0 : Nat) (1 : Nat) ∧
    ¬ compositePracticalAgency.Broadens compositeAptitudeRoster (4 : Nat) (1 : Nat) (0 : Nat) := by
  have perceived : PerceivesBodilyOperation (N := featureConceptualEdgeEpisode) (3 : Nat) (4 : Nat) false :=
    ⟨Sum.inl 8,compositeOperation108.represents,compositeOperation108.accessible⟩
  have gain : compositePracticalAgency.Broadens compositeAptitudeRoster (4 : Nat) (0 : Nat) (1 : Nat) := by
    refine ⟨fun o old => ⟨old.1,.inr rfl,old.2.2⟩,fun _ z => z, false,.inl ⟨⟨rfl,.inr rfl,perceived⟩,?_⟩⟩
    rintro ⟨_,⟨_,eq⟩ | impossible,_⟩
    · exact Bool.noConfusion eq
    · exact (by decide : (0 : Nat) ≠ 1) impossible
  exact ⟨gain,fun reverse => by
    have had := reverse.1 false ⟨rfl,.inr rfl,perceived⟩
    rcases had.2.1 with h | h
    · exact Bool.noConfusion h.2
    · exact (by decide : (0 : Nat) ≠ 1) h⟩

theorem compositeIV43SadnessAndRestraintAreNotIdentified :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (52 : Nat) true .sadness ∧
    compositeAffect.Suffers (3 : Nat) (5 : Nat) ∧
    featurePressure true true (5 : Nat) < featurePressure true false (5 : Nat) ∧
    ¬ featurePressure false true (5 : Nat) < featurePressure false false (5 : Nat) :=
  ⟨compositeActualIII42ExpectedResponseNotRecipientOrGift.1,
   compositeActualIII01III03ScopedOrigins.2.1,
   compositeActualIV07ScopedCountermeasure.2.2.2.1,compositeActualIV07ScopedCountermeasure.2.2.2.2⟩

theorem compositeIV44DesireWithLoveNotAComparison :
    compositeAffectiveRecall.Desire (3 : Nat) (120 : Nat) true ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (120 : Nat) true .joy ∧
    ¬ ∃ d : Nat, d ≠ 120 ∧ compositeAffectiveRecall.Desire (3 : Nat) d true := by
  refine ⟨⟨⟨rfl,compositeActualIII14III15RecalledJoy.1⟩,⟨rfl,compositeActualIII09EffortAcrossIdeaKinds.1⟩⟩,
    compositeActualIII46LabelTransfersAttributionNotCause.1,?_⟩
  rintro ⟨d,ne,desire⟩
  exact ne desire.1.1

theorem compositeIV45HatedBodilyCauseNotHumanTarget :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .sadness ∧
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    ¬ compositeEmbodied.N.human (108 : Nat) :=
  ⟨compositeActualIII17SameObjectOpposedOrientations.2.1,
    (compositeActualIV08ScopedObstruction True True).2.1.mpr ⟨trivial,trivial⟩,
    by change (108 : Nat) ≠ 3; decide⟩

/-- Contrast relief with a rival feeling merely occurring. No
interpersonal generous action is inferred from the two affects. -/
theorem compositeIV46PositiveOrientationCoexistsWithSameSadness :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .sadness ∧
    ¬ featurePressure false true (5 : Nat) < featurePressure false false (5 : Nat) :=
  ⟨compositeIII17OppositionDoesNotGiveIV07Restraint.1,
    compositeIII17OppositionDoesNotGiveIV07Restraint.2.1,
    compositeIII17OppositionDoesNotGiveIV07Restraint.2.2.2⟩

theorem compositeIV47FutureImageDoesNotFixDoubtOrGriefTarget :
    (∃ a b : CompositeDatedView compositeOperation120,
      a.reference = .future ∧ b.reference = .future ∧
      a.isolatedOperation = b.isolatedOperation ∧ a.unresolved ∧ ¬ b.unresolved) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) (52 : Nat) true :=
  ⟨compositeActualIII50SameCueNotNecessarilyHope.2.2,
    compositeIII40CannotInferOtherAsRemainingCause.2.1,
    compositeIII40CannotInferOtherAsRemainingCause.2.2⟩

theorem compositeIV48BiasedEsteemAndUnderstandingAtDistinctTargets :
    compositePresentedPraise.esteemOfSelfBeyondMeasure (3 : Nat) (120 : Nat) true ∧
    (compositeUnderstanding True True).understandsIn (3 : Nat) (Sum.inr 6) ∧
    ¬ (compositeUnderstanding True True).impedesUnderstanding (3 : Nat) (120 : Nat) :=
  ⟨compositeActualIV49SelfPredicationOfSamePraise.2.2.1,
    compositeActualIV27KnownObstructionDoesNotEraseAllUnderstanding.2.2.1,
    compositeActualIV27KnownObstructionDoesNotEraseAllUnderstanding.2.2.2.2⟩

theorem compositeIV50AttestedGiftDoesNotIdentifyPity :
    compositePresentedGratitude.gaveBenefit (3 : Nat) (120 : Nat) (106 : Nat) true
      EthicaClosed.ThroughIIIEmbodied.GiftMotive.love ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧ (106 : Nat) ≠ 52 :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,compositeActualIV23IV24DistinctPracticalOrigins.2.2.1,
    compositeActualIII42ExpectedResponseNotRecipientOrGift.1,by decide⟩

/-- The actual realized effects of ideas in this interface are
typed independently of the recorded joy/sadness tokens. -/
theorem compositeNeitherJoyNorGriefIsARealizedIdeaEffect (h : Nat) (i : IdeaCoordinate) (e : Nat)
    (ordinary : e = 51 ∨ e = 52) :
    ¬ compositeScopedAgency.causedThroughIdea h i e := by
  rintro ⟨f,_,_,_,⟨_,eq⟩ | ⟨_,eq⟩⟩
  · rcases ordinary with a | a
    · exact (by decide : (51 : Nat) ≠ 106) (a.symm.trans eq)
    · exact (by decide : (52 : Nat) ≠ 106) (a.symm.trans eq)
  · rcases ordinary with a | a
    · exact (by decide : (51 : Nat) ≠ 5) (a.symm.trans eq)
    · exact (by decide : (52 : Nat) ≠ 5) (a.symm.trans eq)

theorem compositeIV51BorrowedFavorHasNoRealizedIdeaOrigin :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) false .joy ∧
    ¬ ∃ i, compositeScopedAgency.causedThroughIdea (3 : Nat) i (51 : Nat) :=
  ⟨compositeActualIII41FavorAscribedToItsDepictedSubject.1,
    fun ⟨i,h⟩ => compositeNeitherJoyNorGriefIsARealizedIdeaEffect 3 i 51 (.inl rfl) h⟩

theorem compositeIV52ReflectedUnderstandingNotRankedSelfSatisfaction :
    (∃ i, featureConceptualEdgeBase.ideatum i =
      .existence (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6)) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧
      featureConceptualEdgeEpisode.AdequateIdea i) ∧
    compositeSelfKnowledge.knowsSelf (3 : Nat) ∧
    ¬ ∃ x, compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) x true .joy ∧ compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 6) x := by
  obtain ⟨i,target,_,_,sees,adequate,_⟩ := compositeActualII43ScopedRationalReflection
  refine ⟨⟨i,target,sees,adequate⟩,compositeActualII23MediatedSelf.1,?_⟩
  rintro ⟨x,joy,source⟩
  exact compositeNeitherJoyNorGriefIsARealizedIdeaEffect 3 (Sum.inr 6) x
    (.inl (compositeOnlyJoyToken 3 x true joy)) source

theorem compositeIV53UnderstandingAndSadnessAreNotTheSameEffect :
    (compositeUnderstanding True True).understandsIn (3 : Nat) (Sum.inr 6) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 6) (52 : Nat) :=
  ⟨compositeActualIV27KnownObstructionDoesNotEraseAllUnderstanding.2.2.1,
    compositeActualIII42ExpectedResponseNotRecipientOrGift.1,
    compositeNeitherJoyNorGriefIsARealizedIdeaEffect 3 (Sum.inr 6) 52 (.inr rfl)⟩

theorem compositeIV54EarlierAimAndLaterGriefNotOneDeed :
    compositeEarlierReview.aimsAtAct (3 : Nat) (105 : Nat) false ∧
    ¬ compositeAffect.Acts (3 : Nat) (105 : Nat) ∧
    compositePresentedGratitude.gaveBenefit (3 : Nat) (120 : Nat) (106 : Nat) true
      EthicaClosed.ThroughIIIEmbodied.GiftMotive.love ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧ (105 : Nat) ≠ 106 :=
  ⟨compositeActualIII29AimForReviewedActNotAction.1,compositeActualIII29AimForReviewedActNotAction.2.1,
    compositeIV50AttestedGiftDoesNotIdentifyPity.1,compositeIV50AttestedGiftDoesNotIdentifyPity.2.2.1,
    by decide⟩

theorem compositeIV55SelfEstimateDoesNotEraseSelfRecognition :
    compositePresentedPraise.esteemOfSelfBeyondMeasure (3 : Nat) (120 : Nat) true ∧
    compositeSelfKnowledge.knowsSelf (3 : Nat) ∧
    ¬ compositeSelfKnowledge.directSelfKnowledge (3 : Nat) :=
  ⟨compositeActualIV49SelfPredicationOfSamePraise.2.2.1,
    compositeActualII23MediatedSelf.1,compositeActualII23MediatedSelf.2⟩

theorem compositeIV56ExcessiveSelfEstimateCoexistsWithVirtue :
    compositePresentedPraise.esteemOfSelfBeyondMeasure (3 : Nat) (120 : Nat) true ∧
    compositeEthicalVocabulary.VirtuousPower (3 : Nat) (106 : Nat) ∧
    compositePractical.properUtilityBasis (3 : Nat) (106 : Nat) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) :=
  ⟨compositeIV55SelfEstimateDoesNotEraseSelfRecognition.1,
    compositeActualIV22cReasonedActionHasUtilityBasis.1,
    compositeActualIV22cReasonedActionHasUtilityBasis.2,compositeCommonInputRealizesAction⟩

theorem compositeIV57PraiseSourceAndContentNeedNotShareValence :
    compositePresentedPraise.acceptsInOwnName (3 : Nat) (108 : Nat) (120 : Nat) true ∧
    compositePresentedPraise.esteemOfSelfBeyondMeasure (3 : Nat) (120 : Nat) true ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .sadness ∧
    ¬ compositePresentedPraise.esteemOfSelfBeyondMeasure (3 : Nat) (108 : Nat) true :=
  ⟨compositeActualIV49SelfPredicationOfSamePraise.2.1,
    compositeActualIV49SelfPredicationOfSamePraise.2.2.1,
    compositeActualIII17SameObjectOpposedOrientations.2.1,
    compositeActualIV49SelfPredicationOfSamePraise.2.2.2⟩

theorem compositeIV58PraiseResponseIsNotSameRationalEffect :
    compositePresentedPraise.acceptsInOwnName (3 : Nat) (108 : Nat) (120 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) ∧
    ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (51 : Nat) :=
  ⟨compositeActualIV49SelfPredicationOfSamePraise.2.1,
    compositeActualIV49SelfPredicationOfSamePraise.1,compositeCommonInputRealizesAction,
    compositeNeitherJoyNorGriefIsARealizedIdeaEffect 3 (Sum.inr 4) 51 (.inl rfl)⟩

theorem compositeIV59SameSubjectDifferentActAndPassion :
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 8) (5 : Nat) ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    ¬ compositePractical.reasonDirects (3 : Nat) (5 : Nat) :=
  ⟨compositeCommonInputRealizesAction,compositeFragmentaryInputRealizesPassion,
    compositeActualIV23IV24DistinctPracticalOrigins.2.2.1,
    compositeActualIV23IV24DistinctPracticalOrigins.2.2.2.2.2.2⟩

theorem compositeIV60PartOperationAndWholeBodilyGood :
    compositeParts.bodyPartOf (108 : Nat) (4 : Nat) ∧
    featureConceptualEdgeBase.causes (108 : Nat) (.operation (4 : Nat) false) ∧
    compositeAffectiveRecall.Desire (3 : Nat) (120 : Nat) true ∧
    (compositeScopedEthicalVocabulary True True).Good (3 : Nat) (4 : Nat) ∧
    ¬ compositeAffectiveRecall.Desire (3 : Nat) (108 : Nat) true := by
  refine ⟨⟨rfl,.inl rfl⟩,compositeActualIV07ScopedCountermeasure.1,
    compositeIV44DesireWithLoveNotAComparison.1,compositeActualOwnBodyHelpful,?_⟩
  intro desire
  exact (by decide : (108 : Nat) ≠ 120) desire.1.1

/-- Interpret a positive subjective appraisal by one attended,
positively felt orientation to the same desired target. This is
not an independent cause or a certifying moral judgment. -/
def compositeAppraisedFavorably (h e : Nat) (t : Bool) : Prop :=
  compositeAffectiveRecall.Desire h e t ∧
  compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution h e t .joy

theorem compositeActualIV19FavorableAppraisalAndSameAim :
    compositeAppraisedFavorably (3 : Nat) (120 : Nat) false ∧
    compositePresentedPracticalAim.aimsToProduce (3 : Nat) (120 : Nat) false ∧
    compositeConatus.SameOperativeProfile (3 : Nat) ∧
    ¬ (compositeScopedEthicalVocabulary True True).Good (3 : Nat) (120 : Nat) ∧
    ¬ compositeAffectiveRecall.efficientSource (120 : Nat) (51 : Nat) := by
  exact ⟨⟨⟨⟨rfl,⟨rfl,.inr (.inl ⟨rfl,.inl rfl⟩)⟩⟩,
       ⟨rfl,compositeActualIII09EffortAcrossIdeaKinds.1⟩⟩,
      compositeActualIII27EarlierNeutralityWithCurrentJoy.2.1⟩,
    compositeActualIII28AimNotLaterExistence.1,compositeActualIV20IV21OneCapacityOrderAndDesire.1,
    fun good => (by decide : (120 : Nat) ≠ 4) good.1.1.2,
    compositeActualIII27EarlierNeutralityWithCurrentJoy.2.2⟩

theorem compositeIV61ReasonedEffortNotWitnessedAppetitiveTarget :
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) ∧
    compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    compositeAffectiveRecall.Desire (3 : Nat) (120 : Nat) true ∧
    ¬ compositeAffectiveRecall.Desire (3 : Nat) (106 : Nat) true :=
  ⟨compositeCommonInputRealizesAction,compositeActual106Persists,
    compositeIV44DesireWithLoveNotAComparison.1,compositeIII58AdequateActNotExistingJoyOrDesire.2.2⟩

theorem compositeIV62ReasonAboutEssenceNotDatedExistenceProfile :
    IsKind featureConceptualEdgeEpisode compositeKnowledgeRoutes (3 : Nat) (Sum.inr 6) .second ∧
    (compositeUnderstanding True True).understandsIn (3 : Nat) (Sum.inr 6) ∧
    ¬ ∃ x, featureConceptualEdgeBase.ideatum (Sum.inr 6) = .existence x :=
  ⟨compositeII44ActualReasonedIdeaHasEssenceTarget.1,
    compositeActualIV27KnownObstructionDoesNotEraseAllUnderstanding.2.2.1,
    compositeII44ActualReasonedIdeaHasEssenceTarget.2.2⟩

inductive CompositeChoiceGround | comparison | fear
  deriving DecidableEq

/-- Explicit comparative test, not an assertion that the two
motivations were realized in the source carrier. -/
def compositeChosenComparisonOption (_ : CompositeChoiceGround) : Bool := true

theorem compositeIV63SameSelectionAllowsDifferentGrounds :
    compositeChosenComparisonOption .comparison = compositeChosenComparisonOption .fear ∧
    CompositeChoiceGround.comparison ≠ CompositeChoiceGround.fear ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (52 : Nat) :=
  ⟨rfl,by decide,compositeActualIII42ExpectedResponseNotRecipientOrGift.1,
    compositeNeitherJoyNorGriefIsARealizedIdeaEffect 3 (Sum.inr 4) 52 (.inr rfl)⟩

theorem compositeIV64ActualObstructionAndDifferentIdeaScopes :
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    (compositeScopedConsciousEvaluation True True).sadnessAs (3 : Nat) (4 : Nat) false (Sum.inl 8) ∧
    ¬ featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 8) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 219) :=
  ⟨(compositeActualIV08ScopedObstruction True True).2.1.mpr ⟨trivial,trivial⟩,
    (compositeActualIV08ScopedObstruction True True).2.2.1.mpr trivial,
    fun a => ((compositeAdequacyIffNotFragmentary _).mp a) (.inr rfl),
    compositeIV15TrueAdequateEvaluationDoesNotIdentifyDesire.2.1⟩

/-- Supply an explicit toy order over the two distinct, already
perceived bodily operations. The order is not learned from them. -/
def compositeComparisonChoice : EthicaClosed.FeasibleChoiceOrder featureConceptualEdgeBase where
  available (h : Nat) (o : Bool) _ := h = 3 ∧
    PerceivesBodilyOperation (N := featureConceptualEdgeEpisode) h (4 : Nat) o
  better _ (p : Bool) _ (q : Bool) _ := p = true ∧ q = false
  judgedRelativelyGood _ (p : Bool) _ (q : Bool) _ := p = true ∧ q = false
  rationallyPrefers _ (p : Bool) _ (q : Bool) _ := p = true ∧ q = false
  comparisonMakesThisOptionRelativelyGood _ _ _ _ _ _ _ r := r
  rationallySeeksTheRelativeGood _ _ _ _ _ r _ _ := r

theorem compositeIV65OrderedOptionsBothPerceived :
    compositeComparisonChoice.rationallyPrefers (3 : Nat) true .present false .present :=
  compositeComparisonChoice.IV65 (3 : Nat) true false .present .present
    ⟨rfl,Sum.inl 8,compositeOperation120.represents,compositeOperation120.accessible⟩
    ⟨rfl,Sum.inl 8,compositeOperation108.represents,compositeOperation108.accessible⟩ ⟨rfl,rfl⟩

theorem compositeIV66DatePreservedOrderDoesNotFixMotive :
    compositeComparisonChoice.rationallyPrefers (3 : Nat) true .future false .present ∧
    compositeChosenComparisonOption .comparison = (true : Bool) ∧
    compositeChosenComparisonOption .fear = (true : Bool) ∧
    CompositeChoiceGround.comparison ≠ CompositeChoiceGround.fear :=
  ⟨compositeComparisonChoice.IV65 (3 : Nat) true false .future .present
    ⟨rfl,Sum.inl 8,compositeOperation120.represents,compositeOperation120.accessible⟩
    ⟨rfl,Sum.inl 8,compositeOperation108.represents,compositeOperation108.accessible⟩ ⟨rfl,rfl⟩,
    rfl,rfl,by decide⟩

/-- A model-side check, not a ruling on the textual identity of the
axiom cited by IV.31. Formal commonality is weaker than agreement
in the relevant power. -/
theorem compositeIV31FormalCommonalityDoesNotCertifyGood :
    compositeEthicalVocabulary.Good (3 : Nat) (4 : Nat) ∧
    (∃ a, featureConceptualEdgeBase.ofAttribute (4 : Nat) a ∧
      featureConceptualEdgeBase.ofAttribute (108 : Nat) a) ∧
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    ¬ (compositeScopedEthicalVocabulary True True).Good (3 : Nat) (108 : Nat) := by
  obtain ⟨a,_,_,x,y,_⟩ := compositeIV29BodilyEffectSharedWithoutAgreement.1
  exact ⟨compositeActualOwnBodyHelpful,⟨a,x,y⟩,compositeIV29BodilyEffectSharedWithoutAgreement.2.1,
    fun h => (by decide : (108 : Nat) ≠ 4) h.1.1.2⟩

theorem compositeIV67LifeAndReasonedEffortNotFearEpisode :
    compositePractical.desiresActualLife (3 : Nat) ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    ¬ compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (106 : Nat) true .sadness :=
  ⟨compositeActualIV20IV21OneCapacityOrderAndDesire.2.2.2,
    compositeActualIV23IV24DistinctPracticalOrigins.2.2.1,compositeActual106Persists,
    fun sad => (by decide : (106 : Nat) ≠ 52) (compositeOnlySadnessToken 3 106 true sad)⟩

theorem compositeIV68AdequateAndInadequateNotBornFreeAntecedent :
    (compositeUnderstanding True True).understandsIn (3 : Nat) (Sum.inr 6) ∧
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    ¬ ∀ i, featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i →
      featureConceptualEdgeEpisode.AdequateIdea i := by
  refine ⟨compositeActualIV27KnownObstructionDoesNotEraseAllUnderstanding.2.2.1,
    compositeIV64ActualObstructionAndDifferentIdeaScopes.1,?_⟩
  intro all
  exact compositeIV64ActualObstructionAndDifferentIdeaScopes.2.2.1
    (all (Sum.inl 8) compositeActualII22ProperReflection.1)

theorem compositeIV69RestraintComparisonDependsOnActualCoupling :
    compositeAttribution.equalForce (3 : Nat) (51 : Nat) (52 : Nat) true ∧
    featurePressure true true (5 : Nat) < featurePressure true false (5 : Nat) ∧
    ¬ featurePressure false true (5 : Nat) < featurePressure false false (5 : Nat) :=
  ⟨compositeActualIII17SameObjectOpposedOrientations.2.2.2.1,
    compositeActualIV07ScopedCountermeasure.2.2.2.1,compositeActualIV07ScopedCountermeasure.2.2.2.2⟩

theorem compositeIV70LoveGiftDoesNotPrecludeExpectingThanks :
    compositePresentedGratitude.gaveBenefit (3 : Nat) (120 : Nat) (106 : Nat) true
      EthicaClosed.ThroughIIIEmbodied.GiftMotive.love ∧
    compositePresentedGratitude.expectsThanks (3 : Nat) (120 : Nat) (106 : Nat) (108 : Nat) true ∧
    ¬ compositePresentedGratitude.gaveBenefit (3 : Nat) (120 : Nat) (106 : Nat) true
      EthicaClosed.ThroughIIIEmbodied.GiftMotive.anticipatedEsteem :=
  ⟨compositeIV50AttestedGiftDoesNotIdentifyPity.1,⟨rfl,rfl,rfl,rfl,rfl⟩,fun claim =>
    by cases claim.2.2.2.2⟩

theorem compositeIV71GiftAndReasonNotTwoHumanReciprocity :
    compositePresentedGratitude.gaveBenefit (3 : Nat) (120 : Nat) (106 : Nat) true
      EthicaClosed.ThroughIIIEmbodied.GiftMotive.love ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    ¬ ∃ (h j : Nat), compositeEmbodied.N.human h ∧ compositeEmbodied.N.human j ∧ h ≠ j :=
  ⟨compositeIV50AttestedGiftDoesNotIdentifyPity.1,compositeIV50AttestedGiftDoesNotIdentifyPity.2.1,
    compositeIII51CarrierHasNoDistinctHumanPair⟩

theorem compositeIV72TruePremiseIsNotSharedFaithfulness :
    featureConceptualEdgeBase.isTrueIdea (Sum.inr 6) ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    ¬ Nonempty (EthicaPartIV.Agreement compositeEthicalVocabulary compositeConatus) :=
  ⟨compositeActualII41II42DistinctRoutes.2.2.2.1,
    compositeIV35ActualReasonNotHumanAgreement.1,compositeIV35ActualReasonNotHumanAgreement.2.2⟩

theorem compositeIV73ExternalMeansDoesNotAddASecondAdmissibleCase :
    (compositeUnderstanding True True).externalMeans (3 : Nat) (120 : Nat) ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    ¬ ∃ w, featureConceptualEdgeBase.isCase w ∧ ¬ compositeOldSupport w ∧
      (compositeOldSupport w ∨ compositeSocialSupport w) :=
  ⟨compositeActualIV25IV26ExternalMeansAndSameReasonedEffort.1,
    compositeActualIV23IV24DistinctPracticalOrigins.2.2.1,compositeActualIII31SocialReasonNoNewCase.2.2⟩

theorem compositeV10ReasonedDerivationDoesNotSeparateBodilyPercepts :
    compositeActualDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
    (compositeUnderstanding True True).contributesToUnderstanding (3 : Nat) (4 : Nat) ∧
    (∀ i j : IdeaCoordinate, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) false →
      featureConceptualEdgeEpisode.occurrenceRepresentedBy j (4 : Nat) true → i = j) :=
  ⟨compositeActualII40AndIII01Scope.1,compositeActualIV27KnownObstructionDoesNotEraseAllUnderstanding.1,
    compositeV01NotAnOrderOfTwoContemplatedOperations.2.2.2⟩

theorem compositeV11RecalledJoyAndAtMostOneRecallTime :
    compositeAttribution.elicited (3 : Nat) (120 : Nat) (51 : Nat) true ∧
    compositeC.RecallWindow compositeAffectionLayer (3 : Nat) (108 : Nat) (fun _ => True) [true] ∧
    ∀ ts : List Bool, compositeC.RecallWindow compositeAffectionLayer (3 : Nat) (108 : Nat)
      (fun _ => True) ts → ts.length ≤ 1 :=
  ⟨compositeActualIII14III15RecalledJoy.2.1,compositeActualV13OneRecallNotTwo.1,
    compositeActualV13OneRecallNotTwo.2⟩

theorem compositeV12AdequateConclusionNotOperationImage :
    compositeImagination.remembersAt (3 : Nat) (108 : Nat) true ∧
    (compositeUnderstanding True True).understandsIn (3 : Nat) (Sum.inr 6) ∧
    ¬ featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inr 6) (4 : Nat) false :=
  ⟨compositeActualDelayedTraceAndAssociation.2.2.2.2,
    compositeActualIV27KnownObstructionDoesNotEraseAllUnderstanding.2.2.1,
    fun k => Sum.noConfusion k.1⟩

/-- Actual joy and adequate recognition coexist without a finite
    externally attributed love directed at God in this episode. -/
theorem compositeV15JoyAndRecognitionWithoutDivineDirectedEpisode :
    (∃ q : IdeaCoordinate,
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) q ∧
      featureConceptualEdgeEpisode.AdequateIdea q) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    ¬ compositeEmbodied.DirectedEpisode compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (0 : Nat) (51 : Nat) true .joy := by
  obtain ⟨e,i,q,joint,via,cause,inGod,rep,feature,seen,adequate,different⟩ :=
    compositeActualV14AdequateAspectAndImmanentDependence true
  exact ⟨⟨q,seen,adequate⟩,compositeActualV09SameJoyUnderRedistributedAttention.2.1,
    fun directed => compositeV15TwoComparabilityObstructions.2 (3 : Nat) (51 : Nat) true directed.2⟩

theorem compositeV16MoreAttributionIsNotDominanceOfDivineLove :
    compositeAttentionLayer.harmsLess (3 : Nat) (51 : Nat) true .broad .narrow ∧
    (∀ h x : Nat, ∀ t : Bool, ¬ compositeAffectiveRecall.attributesExternally h (0 : Nat) x t) :=
  ⟨compositeActualV09SameJoyUnderRedistributedAttention.2.2.1,compositeV15TwoComparabilityObstructions.2⟩

/-- Exclusion of ordinary reciprocity is compatible with the
    asymmetric intellectual relation of V.36 in the same carrier. -/
theorem compositeV19V20OrdinaryLoveAndV36IntellectualRelationDistinct :
    (¬ ∃ (x : Nat) (t : Bool),
      compositeEmbodied.DirectedEpisode compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (0 : Nat) (3 : Nat) x t .joy) ∧
    (∀ t : Bool, ¬ compositeEmbodied.AffectiveOrientation compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution (3 : Nat) (0 : Nat) t .joy) ∧
    EthicaPartV.IntellectuallyLoves compositeLoveVocabulary (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    compositeLoveVocabulary.representsRestrictedActivity (3 : Nat) (0 : Nat) (Sum.inr 6) (Sum.inl 0) :=
  ⟨compositeActualV19OrdinaryReciprocationExcluded.1 (3 : Nat),
    compositeV20OrdinaryExistingLoveNotGiven.1,
    compositeActualV35V36SameDerivationDifferentIdeas.2.1,
    compositeActualV35V36SameDerivationDifferentIdeas.2.2.1⟩

theorem compositeV32IntellectualFulfillmentNotARecordedTemporalJoy :
    EthicaPartV.IntellectuallyLoves compositeLoveVocabulary (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    ¬ compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (106 : Nat) true .joy :=
  ⟨compositeActualV35V36SameDerivationDifferentIdeas.2.1,compositeIII58AdequateActNotExistingJoyOrDesire.2.1⟩

/-- The restriction keeps the God fixed, while the infinite
    comprehensive idea is not the finite person's idea. -/
theorem compositeV35V36FixedGodAndDistinctIntellectualIdeas :
    featureConceptualEdgeBase.InGod (0 : Nat) (3 : Nat) ∧
    featureConceptualEdgeBase.ConceivedThroughGod (0 : Nat) (3 : Nat) ∧
    compositeLoveVocabulary.intellectualInfinity (Sum.inl 0) ∧
    (¬ compositeLoveVocabulary.intellectualInfinity (Sum.inr 6)) ∧
    compositeLoveVocabulary.representsRestrictedActivity (3 : Nat) (0 : Nat) (Sum.inr 6) (Sum.inl 0) := by
  obtain ⟨_,inside,through⟩ := compositeEternalKnowledge.V36SameGodForFiniteDependence
    (3 : Nat) (0 : Nat) (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool))
  have old := compositeActualV35V36SameDerivationDifferentIdeas.2.2
  exact ⟨inside,through,rfl,old.2,old.1⟩

/-- The adequate, intellectually loved result of the actual
    derivation is not the separately occurring temporal joy token. -/
theorem compositeV31V32AdequateIntuitionAndDatedJoyStayDistinct :
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 6) ∧
    EthicaPartV.IntellectuallyLoves compositeLoveVocabulary (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    (¬ compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (106 : Nat) true .joy) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy := by
  obtain ⟨seen,adequate⟩ := compositeEternalKnowledge.V31AdequacyFromSingletonDerivation
    (3 : Nat) (Sum.inr 4) (Sum.inr 6) rfl trivial compositeActualII45ToII47DivineAspect.2.2.2.1
    compositeCommonSeedAdequate compositeActualII40AndIII01Scope.1
  exact ⟨seen,adequate,compositeV32IntellectualFulfillmentNotARecordedTemporalJoy.1,
    compositeV32IntellectualFulfillmentNotARecordedTemporalJoy.2,
    compositeActualV09SameJoyUnderRedistributedAttention.2.1⟩

theorem compositeV33IntellectualLoveWithEternalAspectAtEssenceTag :
    EthicaPartV.IntellectuallyLoves compositeLoveVocabulary (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    compositeLoveVocabulary.eternalLoveAspect (Sum.inr 6) ∧
    ¬ ∃ x, featureConceptualEdgeBase.ideatum (Sum.inr 6) = .existence x :=
  ⟨compositeV32IntellectualFulfillmentNotARecordedTemporalJoy.1,rfl,
    compositeII44ActualReasonedIdeaHasEssenceTarget.2.2⟩

theorem compositeV34TemporalRecordBodyEnduresAndIntellectualLove :
    compositeTemporalMind.bodyEnduresAt (4 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (52 : Nat) true .sadness ∧
    compositeLoveVocabulary.eternalLoveAspect (Sum.inr 6) ∧
    (52 : Nat) ≠ featureConceptualEdgeEpisode.ideaMode (Sum.inr 6) := by
  exact ⟨compositeActualV21RecallRequiresEnduringBody.2.1,
    compositeActualIII42ExpectedResponseNotRecipientOrGift.1,rfl,by change (52 : Nat) ≠ 106; decide⟩

/-- A dated sadness record does not establish the causal classification
    required by V.34 for that record. The existing suffered effect is separate. -/
theorem compositeV33V34EternalLoveAndDatedSadnessNotSameClassification :
    compositeLoveVocabulary.eternalLoveAspect (Sum.inr 6) ∧
    compositeTemporalMind.bodyEnduresAt (4 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositeAffect.Suffers (3 : Nat) (52 : Nat) ∧
    compositeAffect.Suffers (3 : Nat) (5 : Nat) := by
  obtain ⟨endures,sad,eternal,_⟩ := compositeV34TemporalRecordBodyEnduresAndIntellectualLove
  refine ⟨eternal,endures,sad,?_,compositeActualIII01III03ScopedOrigins.2.1⟩
  rintro ⟨_,origin,notClear⟩
  rcases origin with clear | byNumber
  · exact notClear clear
  · exact (by decide : (52 : Nat) ≠ 5) byNumber

theorem compositeV37EternalAspectAndTemporalDisturbanceCoexist :
    EthicaPartV.IntellectuallyLoves compositeLoveVocabulary (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    compositeLoveVocabulary.eternalLoveAspect (Sum.inr 6) ∧
    compositeAffect.Suffers (3 : Nat) (5 : Nat) ∧
    (5 : Nat) ≠ featureConceptualEdgeEpisode.ideaMode (Sum.inr 6) := by
  exact ⟨compositeV33IntellectualLoveWithEternalAspectAtEssenceTag.1,rfl,
    compositeActualIII01III03ScopedOrigins.2.1,by change (5 : Nat) ≠ 106; decide⟩

theorem compositeV38SameAdequateReasonAndTemporalRecall :
    (compositeUnderstanding True True).understandsIn (3 : Nat) (Sum.inr 6) ∧
    compositeLoveVocabulary.eternalLoveAspect (Sum.inr 6) ∧
    compositeTemporalMind.recallsAt (3 : Nat) (108 : Nat) true ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (108 : Nat) :=
  ⟨compositeActualIV27KnownObstructionDoesNotEraseAllUnderstanding.2.2.1,rfl,
    compositeActualV21RecallRequiresEnduringBody.1,compositeActualV21RecallRequiresEnduringBody.2.2⟩

theorem compositeV37V38EternalAspectDoesNotFixTemporalRecall :
    compositeLoveVocabulary.eternalLoveAspect (Sum.inr 6) ∧
    (compositeUnderstanding True True).understandsIn (3 : Nat) (Sum.inr 6) ∧
    compositeTemporalMind.recallsAt (3 : Nat) (108 : Nat) true ∧
    ¬ compositeTemporalMind.recallsAt (3 : Nat) (108 : Nat) false := by
  obtain ⟨understands,eternal,recall,_⟩ := compositeV38SameAdequateReasonAndTemporalRecall
  refine ⟨eternal,understands,recall,?_⟩
  intro recalled
  have raw : compositeImagination.remembersAt (3 : Nat) (108 : Nat) false := recalled
  have timeTrue : false = true := raw.2.1
  cases timeTrue

theorem compositeV39BodilyRangeDoesNotCountEternalContents :
    (∀ o : Bool, PerceivesBodilyOperation (N := featureConceptualEdgeEpisode) (3 : Nat) (4 : Nat) o) ∧
    EthicaPartV.IntellectuallyLoves compositeLoveVocabulary (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    (∀ i j : IdeaCoordinate, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) false →
      featureConceptualEdgeEpisode.occurrenceRepresentedBy j (4 : Nat) true → i = j) := by
  refine ⟨?_,compositeV33IntellectualLoveWithEternalAspectAtEssenceTag.1,
    compositeV01NotAnOrderOfTwoContemplatedOperations.2.2.2⟩
  intro o
  cases o
  · exact ⟨Sum.inl 8,compositeOperation108.represents,compositeOperation108.accessible⟩
  · exact ⟨Sum.inl 8,compositeOperation120.represents,compositeOperation120.accessible⟩

def compositeComparedMentalEffects : compositeThroughIIIAgency.ComparedMentalEffects where
  includes (h e : Nat) := h = 3 ∧ (e = 106 ∨ e = 5)
  locates := by
    rintro h e ⟨rfl,rfl | rfl⟩
    · exact ⟨Sum.inr 4,compositeActualII45ToII47DivineAspect.2.2.2.1,
       compositeCommonInputRealizesAction⟩
    · exact ⟨Sum.inl 8,compositeActualII22ProperReflection.1,compositeFragmentaryInputRealizesPassion⟩

theorem compositeV40LocatedActiveAndPassiveEffects :
    compositeComparedMentalEffects.adequateOrigin (3 : Nat) (106 : Nat) ∧
    compositeComparedMentalEffects.inadequateOrigin (3 : Nat) (5 : Nat) :=
  ⟨⟨⟨rfl,.inl rfl⟩,compositeActualIII01III03ScopedOrigins.2.2.1⟩,
   ⟨⟨rfl,.inr rfl⟩,compositeActualIII01III03ScopedOrigins.2.2.2⟩⟩

theorem compositeV39V40SameMindBodilyScopeAndDistinctClassifiedEffects :
    (∀ o : Bool, PerceivesBodilyOperation (N := featureConceptualEdgeEpisode) (3 : Nat) (4 : Nat) o) ∧
    EthicaPartV.IntellectuallyLoves compositeLoveVocabulary (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    compositeComparedMentalEffects.adequateOrigin (3 : Nat) (106 : Nat) ∧
    compositeComparedMentalEffects.inadequateOrigin (3 : Nat) (5 : Nat) ∧
    (¬ compositeComparedMentalEffects.inadequateOrigin (3 : Nat) (106 : Nat)) ∧
    (¬ compositeComparedMentalEffects.adequateOrigin (3 : Nat) (5 : Nat)) := by
  obtain ⟨operations,love,_⟩ := compositeV39BodilyRangeDoesNotCountEternalContents
  obtain ⟨active,passive⟩ := compositeV40LocatedActiveAndPassiveEffects
  exact ⟨operations,love,active,passive,
    compositeThroughIIIAgency.V40LocatedOriginsDisjoint compositeComparedMentalEffects
      (3 : Nat) (106 : Nat) rfl trivial active,
    fun op => compositeThroughIIIAgency.V40LocatedOriginsDisjoint compositeComparedMentalEffects
      (3 : Nat) (5 : Nat) rfl trivial op passive⟩

/-- Two epistemic contexts differ on the eternity input; the known
utility ground is retained, by construction, in both contexts. -/
def compositeRetainedGrounds : compositeVirtue.PracticalEvidenceContext where
  Context := Bool
  knowsEternity c _ := c = true
  hasUtilityReason _ h e := compositePractical.properUtilityBasis h e
  givesPriority _ h e := compositePractical.reasonDirects h e ∧ compositeConatus.effectOfPersistence h e
  prioritizesFromRetainedGround _ _ _ _ directed _ same _ := ⟨directed,same⟩

theorem compositeV41SameActWithRetainedPracticalReasons :
    (false : Bool) ≠ true ∧
    compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    compositePractical.properUtilityBasis (3 : Nat) (106 : Nat) ∧
    compositeRetainedGrounds.givesPriority false (3 : Nat) (106 : Nat) ∧
    compositeRetainedGrounds.givesPriority true (3 : Nat) (106 : Nat) :=
  compositeVirtue.V41FromRetainedGrounds compositeRetainedGrounds (3 : Nat) (106 : Nat) rfl
    (taggedFinite 3 (by decide)) compositeActualIV22cReasonedActionHasUtilityBasis.1 false true
    (by change (false : Bool) ≠ true; decide) rfl compositeActualIV22cReasonedActionHasUtilityBasis.2
    compositeActualIV22cReasonedActionHasUtilityBasis.2

/-- The same act stays rationally preferred in the two contexts,
    even though its effect on another passion needs causal coupling. -/
theorem compositeV41V42SameActKeepsReasonWithoutForcedRestraint :
    compositeRetainedGrounds.givesPriority false (3 : Nat) (106 : Nat) ∧
    compositeRetainedGrounds.givesPriority true (3 : Nat) (106 : Nat) ∧
    EthicaPartV.IntellectuallyLoves compositeLoveVocabulary (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    compositeRestraint true (3 : Nat) (Sum.inr 6) ∧
    ¬ compositeRestraint false (3 : Nat) (Sum.inr 6) := by
  obtain ⟨_,_,_,before,after⟩ := compositeV41SameActWithRetainedPracticalReasons
  obtain ⟨love,_,coupled,notCoupled⟩ := compositeActualV42WithAndWithoutCoupling
  exact ⟨before,after,love,coupled,notCoupled⟩

/-- The good and the bad branch are both nonempty in this scoped
evaluation vocabulary; the self-sustaining body's source operation
is different from the external obstruction's one. -/
def compositeEvaluationsWithBodilyWitness : compositePracticalAgency.BodilyEvaluations where
  covered h x := (compositeScopedEthicalVocabulary True True).Good h x ∨
    (compositeScopedEthicalVocabulary True True).Bad h x
  witnessed := by
    intro h x judged
    rcases judged with good | bad
    · obtain ⟨hh,hx⟩ := good.1.1
      subst h; subst x
      exact ⟨(4 : Nat),true,⟨compositeOperation120.own,featureOwnBody,featureOwnBody,rfl,
        .inr ⟨rfl,rfl,.inl rfl⟩⟩,.inr (.inl rfl),.inr (.inl rfl)⟩
    · obtain ⟨y,_,blocked,_⟩ := bad
      obtain ⟨hh,hx,_⟩ := blocked.1
      subst h; subst x
      exact ⟨(4 : Nat),false,⟨compositeOperation108.own,featureOwnBody,
        compositeBodyAt 108 (by decide) rfl,rfl,compositeActualIV07ScopedCountermeasure.1⟩,
        .inr (.inl rfl),.inr (.inr ⟨by decide,by decide⟩)⟩

theorem compositeBodilyAgreementRepairHasBothEvaluationBranches :
    compositeEvaluationsWithBodilyWitness.covered (3 : Nat) (4 : Nat) ∧
    compositeEvaluationsWithBodilyWitness.covered (3 : Nat) (108 : Nat) ∧
    ∀ x : Nat, compositeEvaluationsWithBodilyWitness.covered (3 : Nat) x →
      ∃ b o a, featureConceptualEdgeBase.AttributeOf a (0 : Nat) ∧
        featureConceptualEdgeEpisode.extendsAttribute a ∧ featureConceptualEdgeBase.ofAttribute b a ∧
        featureConceptualEdgeBase.ofAttribute x a ∧ featureConceptualEdgeEpisode.directMindObject (3 : Nat) b ∧
        featureConceptualEdgeEpisode.objectOccurrence b o ∧ featureConceptualEdgeBase.causes x (.operation b o) := by
  exact ⟨.inl compositeActualOwnBodyHelpful,
    .inr ((compositeActualIV08ScopedObstruction True True).2.1.mpr ⟨trivial,trivial⟩),
    fun x ev => compositePracticalAgency.IV29ForCoveredEvaluations compositeEvaluationsWithBodilyWitness
      (0 : Nat) (3 : Nat) x (mixedGodAt (O := Bool)) ev⟩

/-- Same mind, direct body, seed, conclusion and operative effect
witness the I-II-III-IV-V backbone jointly. In particular, the
virtue below is not witnessed by substituting a new effect for q. -/
theorem compositeJointFivePartBackbone :
    ∃ h b g : Nat, ∃ k q : IdeaCoordinate,
      featureConceptualEdgeBase.God g ∧ featureConceptualEdgeEpisode.human h ∧
      featureConceptualEdgeEpisode.directMindObject h b ∧
      featureConceptualEdgeBase.ideatum k = .essence b ∧
      featureConceptualEdgeBase.ExistsNecessarily (featureConceptualEdgeEpisode.ideaMode k) ∧
      compositeActualDerivation.followsInMind [k] q h ∧ featureConceptualEdgeEpisode.AdequateIdea q ∧
      compositeScopedAgency.causedThroughIdea h k (featureConceptualEdgeEpisode.ideaMode q) ∧
      compositeEthicalVocabulary.VirtuousPower h (featureConceptualEdgeEpisode.ideaMode q) ∧
      compositeConatus.effectOfPersistence h (featureConceptualEdgeEpisode.ideaMode q) ∧
      EthicaPartV.IntellectuallyLoves compositeLoveVocabulary h g q :=
  ⟨3,4,0,Sum.inr 4,Sum.inr 6,mixedGodAt (O := Bool),rfl,compositeActualV22V23SameBodyEssence.1,
    compositeActualV22V23SameBodyEssence.2.1,compositeActualV22V23SameBodyEssence.2.2.2.2.1,
    compositeActualV29ToV31SameAdequateSeed.2.2.1,compositeActualV29ToV31SameAdequateSeed.2.2.2,
    compositeCommonInputRealizesAction,compositeActualIV22cReasonedActionHasUtilityBasis.1,
    compositeActual106Persists,compositeActualV35V36SameDerivationDifferentIdeas.2.1⟩

/-- A precise obstruction to the unrepaired composite package.
The incompatibility is with these interfaces on this carrier,
not a global inconsistency judgment on the Latin text. -/
theorem compositeUnrepairedBoundaryInterfacesUninhabited :
    ¬ Nonempty (EthicaPartIV.Agreement compositeEthicalVocabulary compositeConatus) ∧
    ¬ Nonempty (EthicaClosed.ThroughIIIEmbodied.DivinePassivityScope compositeEmbodied
      compositeAffectionLayer compositeAffectiveRecall compositeAttribution compositeTruth) ∧
    ¬ ∃ (h j : Nat), compositeEmbodied.N.human h ∧ compositeEmbodied.N.human j ∧ h ≠ j :=
  ⟨compositeIV29HumanLevelAgreementInterfaceObstructed.2.2,
    compositeV17TruthOfPerceptNotAdequacy.2.2.2,compositeIII51CarrierHasNoDistinctHumanPair⟩

def compositeDivineCausalSubjectScope :
    EthicaClosed.ThroughIIIEmbodied.DivineCausalSubjectScope compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution where
  contributesOnlyAsEntireCause := by
    intro g e god contributes
    have gz := god.1.1
    subst g
    rcases contributes with exactNature | other
    · exact exactNature
    · have e2 : e = (2 : Nat) := other
      subst e
      exact .inl ⟨rfl,by decide⟩
  transitionRequiresChangeInDivineExpression := by
    intro g e t god affect
    have gz := god.1.1
    have human : g = (3 : Nat) := affect.elim (fun joy => joy.1.1) (fun sad => sad.1.1)
    exact ((by decide : (0 : Nat) ≠ 3) (gz.symm.trans human)).elim

theorem compositeV17CausalScopeAndDifferentTruthBearers :
    (∀ x : Nat, ¬ compositeAffect.Suffers (0 : Nat) x) ∧
    (∀ (x : Nat) (t : Bool),
      ¬ compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (0 : Nat) x t .joy ∧
      ¬ compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (0 : Nat) x t .sadness) ∧
    (∃ i, featureConceptualEdgeEpisode.comprehensiveIdeaOf i (0 : Nat) ∧
      featureConceptualEdgeEpisode.AdequateIdea i) ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inl 8) ∧
    ¬ featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 8) ∧ compositeAffect.Suffers (3 : Nat) (5 : Nat) := by
  have h := compositeEmbodied.V17FromCausalSubject compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositeDivineCausalSubjectScope (0 : Nat) (mixedGodAt (O := Bool))
  have full := EthicaPartII.Extended.II03 featureExtendedI compositeC.toThroughII.II
    (0 : Nat) (mixedGodAt (O := Bool))
  obtain ⟨i,comprehensive,_,_⟩ := full
  have exactI : i = (Sum.inl 0 : IdeaCoordinate) := comprehensive.1
  subst i
  have intact : ¬ compositeFragmentaryInput (Sum.inl 0) := by simp [compositeFragmentaryInput]
  exact ⟨h.1,h.2,⟨Sum.inl 0,comprehensive,(compositeAdequacyIffNotFragmentary _).mpr intact⟩,
    compositeV17TruthOfPerceptNotAdequacy.2.1,compositeV17TruthOfPerceptNotAdequacy.2.2.1,
    compositeActualIII01III03ScopedOrigins.2.1⟩

def dualPerson (h : Nat) : Prop := h = 3 ∨ h = 107

def dualIntrinsic (w : Bool) (h : Nat) : Prop := w = false ∨ ¬ dualPerson h

/-- Extend the human profiles on the very same Part I carrier,
without equating the second person with her body or idea. The
causal/occurrence layer is deliberately unchanged at this stage. -/
def dualConstitutionVocabulary : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { featureConceptualEdgeEpisode with
    human := dualPerson
    mind := dualPerson
    thinks := dualPerson
    formsConcept h _ := dualPerson h
    conceptFollowsThinking h _ := dualPerson h
    mindActsInConcept h _ := dualPerson h
    intrinsicExists := dualIntrinsic
    intrinsicConceptAvailable := dualIntrinsic
    primaryIdeaFor i (h : Nat) := featureConceptualEdgeEpisode.primaryIdeaFor i h ∨
      (h = 107 ∧ i = (Sum.inl 108 : IdeaCoordinate))
    directMindObject (h b : Nat) := featureConceptualEdgeEpisode.directMindObject h b ∨
      (h = 107 ∧ b = 108)
    humanComposedOf (h b : Nat) i := featureConceptualEdgeEpisode.humanComposedOf h b i ∨
      (h = 107 ∧ b = 108 ∧ i = (Sum.inl 108 : IdeaCoordinate))
    partOfInfiniteIntellect := dualPerson
    sensedAffection (h b a : Nat) := featureConceptualEdgeEpisode.sensedAffection h b a ∨
      (h = 107 ∧ b = 108 ∧ a = 108)
    sensesOrPerceives (h x : Nat) := featureConceptualEdgeEpisode.sensesOrPerceives h x ∨
      (h = 107 ∧ x = 108)
    divineIdeaQuaMind i (h : Nat) := featureConceptualEdgeEpisode.divineIdeaQuaMind i h ∨
      (h = 107 ∧ i = (Sum.inl 108 : IdeaCoordinate))
    perceivesOccurrenceIdea (h : Nat) i := featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∨
      (h = 107 ∧ i = (Sum.inl 108 : IdeaCoordinate)) }

theorem dualConstitutionVocabularyCore : dualConstitutionVocabulary.CoreLaws := by
  refine ⟨?_,fun _ _ h => h.1,featureRepairedPartIICore.d5,featureRepairedPartIICore.d6,
    ?_,fun _ h => h,featureRepairedPartIICore.a3,?_,?_⟩
  · intro x y
    constructor
    · intro entails w hw
      have route := entails w hw
      have rw : dualConstitutionVocabulary.intrinsicExists w y ↔
          dualConstitutionVocabulary.intrinsicExists w x :=
        ⟨fun hy => Classical.byContradiction (fun nx => route.2 nx hy),route.1⟩
      exact ⟨rw,rw⟩
    · intro entails w hw
      exact ⟨(entails w hw).1.mpr,fun nx hy => nx ((entails w hw).1.mp hy)⟩
  · intro h human
    have notSelf : ¬ featureConceptualEdgeBase.SelfCause h := by
      rcases human with eq | eq <;> subst h <;> change _ ≠ (0 : Nat) <;> decide
    exact ⟨notSelf,false,true,trivial,trivial,.inl rfl,
      fun no => (no.resolve_left Bool.noConfusion) human⟩
  · obtain ⟨h,x,a,b,hh,existsH,ne,first,second⟩ := featureRepairedPartIICore.a4
    exact ⟨h,x,a,b,.inl hh,existsH,ne,.inl first,.inl second⟩
  · intro h x human singular seen
    rcases seen with o | n
    · have oldHuman : featureConceptualEdgeEpisode.human h := o.1
      exact featureRepairedPartIICore.a5 h x oldHuman singular o
    · have body := n.2
      subst x
      exact .inl (compositeBodyAt 108 (by decide) rfl)

theorem dualConstitutionSeparatesBothActualMindsAndBodies :
    ∃ h k b c : Nat, ∃ i j : IdeaCoordinate,
      h ≠ k ∧ b ≠ c ∧ i ≠ j ∧ dualConstitutionVocabulary.human h ∧ dualConstitutionVocabulary.human k ∧
      featureConceptualEdgeBase.Exists h ∧ featureConceptualEdgeBase.Exists k ∧
      dualConstitutionVocabulary.Body b ∧ dualConstitutionVocabulary.Body c ∧
      dualConstitutionVocabulary.directMindObject h b ∧ dualConstitutionVocabulary.directMindObject k c ∧
      dualConstitutionVocabulary.primaryIdeaFor i h ∧ dualConstitutionVocabulary.primaryIdeaFor j k ∧
      featureConceptualEdgeBase.ideatum i = .existence b ∧ featureConceptualEdgeBase.ideatum j = .existence c ∧
      featureConceptualEdgeBase.Exists (dualConstitutionVocabulary.ideaMode i) ∧
      featureConceptualEdgeBase.Exists (dualConstitutionVocabulary.ideaMode j) ∧
      ¬ dualConstitutionVocabulary.directMindObject h c ∧ ¬ dualConstitutionVocabulary.directMindObject k b := by
  refine ⟨3,107,4,108,Sum.inl 4,Sum.inl 108,by decide,by decide,by decide,.inl rfl,.inr rfl,
    trivial,trivial,featureOwnBody,compositeBodyAt 108 (by decide) rfl,
    .inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,rfl,rfl,trivial,trivial,?_,?_⟩
  · rintro (old | added)
    · exact (by decide : (108 : Nat) ≠ 4) old.2
    · exact (by decide : (3 : Nat) ≠ 107) added.1
  · rintro (old | added)
    · exact (by decide : (107 : Nat) ≠ 3) old.1
    · exact (by decide : (4 : Nat) ≠ 108) added.2

/-- The intended second subject is not yet a model of II.13's
bridge: the inherited occurrence operation can only land on 4,
where the second subject does not perceive the inherited image. -/
theorem dualConstitutionNeedsNewOccurrenceInterface :
    ¬ Nonempty (MindBodyBridges dualConstitutionVocabulary) := by
  rintro ⟨bridge⟩
  obtain ⟨b,aff,j,o,_,_,_,tag,occurs,seen⟩ :=
    bridge.b13SensedBodySample (107 : Nat) (.inr rfl) trivial
  have b4 : b = (4 : Nat) := occurs
  subst b
  have impossible := seen (Sum.inl 8) ⟨rfl,rfl⟩
  rcases impossible with old | added
  · rcases old with core | reflex
    · exact (by decide : (107 : Nat) ≠ 3) core.2
    · exact (by decide : (107 : Nat) ≠ 3) reflex.2
  · exact (by decide : (Sum.inl 8 : IdeaCoordinate) ≠ Sum.inl 108) added.2

/-- Choose the second direct object at 112. Unlike 108 it already has
a finite downstream existence effect on the fixed carrier (108).
The mental edge runs from the formal mode of idea112 to that of idea108,
not from either body into thought. -/
def dualCausalIdeaMode (i : IdeaCoordinate) : Nat :=
  if i = Sum.inl 112 then occurrenceMode (Sum.inl 109)
  else if i = Sum.inl 109 then occurrenceMode (Sum.inl 112)
  else occurrenceMode i

def dualCausalOccurrenceVocabulary : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { dualConstitutionVocabulary with
    ideaMode := dualCausalIdeaMode
    primaryIdeaFor i (h : Nat) := featureConceptualEdgeEpisode.primaryIdeaFor i h ∨
      (h = 107 ∧ i = (Sum.inl 112 : IdeaCoordinate))
    directMindObject (h b : Nat) := featureConceptualEdgeEpisode.directMindObject h b ∨
      (h = 107 ∧ b = 112)
    humanComposedOf (h b : Nat) i := featureConceptualEdgeEpisode.humanComposedOf h b i ∨
      (h = 107 ∧ b = 112 ∧ i = (Sum.inl 112 : IdeaCoordinate))
    sensedAffection (h b a : Nat) := featureConceptualEdgeEpisode.sensedAffection h b a ∨
      (h = 107 ∧ b = 112 ∧ a = 108)
    sensesOrPerceives (h x : Nat) := featureConceptualEdgeEpisode.sensesOrPerceives h x ∨
      (h = 107 ∧ x = 112)
    objectOccurrence (b : Nat) (o : Bool) := featureConceptualEdgeEpisode.objectOccurrence b o ∨
      (b = 112 ∧ o = true)
    occurrenceRepresentedBy i (b : Nat) (o : Bool) :=
      featureConceptualEdgeEpisode.occurrenceRepresentedBy i b o ∨
      (i = (Sum.inl 108 : IdeaCoordinate) ∧ b = 112 ∧ o = true) }

private theorem dualOccurrenceBodilyEdge :
    featureConceptualEdgeBase.causes (112 : Nat) (.existence (108 : Nat)) :=
  .inl (.inl (.inr ⟨by decide,rfl⟩))

theorem dualCausalOccurrenceBridges : ObjectOccurrenceBridges dualCausalOccurrenceVocabulary := by
  constructor
  · intro g root x o j hg full real tag fin occurs
    rcases occurs with old | new
    · obtain ⟨i,rep,sg,det⟩ := featureJointOccurrences.b09cComprehensiveIdeaCoversFormallyOperatingOccurrence
        g root x o j hg full real tag fin old
      exact ⟨i,.inl rep,sg,det⟩
    · obtain ⟨rfl,rfl⟩ := new
      exact ⟨Sum.inl 108,.inr ⟨rfl,rfl,rfl⟩,⟨(108 : Nat),rfl,taggedFinite 108 (by decide)⟩,trivial⟩
  · intro x o i rep
    rcases rep with old | new
    · exact featureJointOccurrences.b09cOccurrenceHasCausalTarget x o i old
    · obtain ⟨rfl,rfl,rfl⟩ := new
      exact ⟨(108 : Nat),rfl,dualOccurrenceBodilyEdge⟩
  · intro x o i j p tag rep occ link cause
    rcases rep with old | new
    · have xx : (x : Nat) = (4 : Nat) := old.2
      have occOld : featureConceptualEdgeEpisode.objectOccurrence x o := xx
      have ii : i = (Sum.inl 8 : IdeaCoordinate) := old.1
      subst i
      have mode : dualCausalIdeaMode (Sum.inl 8) = occurrenceMode (Sum.inl 8) := by decide
      change featureConceptualEdgeBase.causes (dualCausalIdeaMode p)
        (.existence (dualCausalIdeaMode (Sum.inl 8))) at cause
      rw [mode] at cause
      by_cases eq : p = Sum.inl 112
      · subst p
        have impossible := (featureExistenceCauseIff _ _).mp
          (compositeFormalExistenceOnly _ (Sum.inl 8) cause)
        have no : ¬ occurrenceBase.causes (dualCausalIdeaMode (Sum.inl 112))
            (.existence (occurrenceMode (Sum.inl 8))) := by
          change ¬ (639 = 0 ∨ (3 ≤ 219 ∧ 639 = 223))
          decide
        exact (no impossible).elim
      · by_cases eq' : p = Sum.inl 109
        · subst p
          have impossible := (featureExistenceCauseIff _ _).mp
            (compositeFormalExistenceOnly _ (Sum.inl 8) cause)
          have no : ¬ occurrenceBase.causes (dualCausalIdeaMode (Sum.inl 109))
              (.existence (occurrenceMode (Sum.inl 8))) := by
            change ¬ (651 = 0 ∨ (3 ≤ 219 ∧ 651 = 223))
            decide
          exact (no impossible).elim
        · rw [dualCausalIdeaMode,if_neg eq,if_neg eq'] at cause
          exact featureJointOccurrences.b09cCausalEdgeAndFormalPredecessorAlign x o (Sum.inl 8) j p
            tag old occOld link cause
    · obtain ⟨rfl,rfl,rfl⟩ := new
      have baseCause (j : IdeaCoordinate)
          (h : featureConceptualEdgeBase.causes (dualCausalIdeaMode p) (.existence (occurrenceMode j))) :=
        (featureExistenceCauseIff _ _).mp (compositeFormalExistenceOnly _ j h)
      have old := baseCause (Sum.inl 108) cause
      have modeEq : dualCausalIdeaMode p = occurrenceMode (Sum.inl 109) := by
        rcases old with z | edge
        · unfold dualCausalIdeaMode at z
          split at z
          · exact ((occurrenceIdeaHasThoughtAttribute (Sum.inl 109)).1 z).elim
          · split at z
            · exact ((occurrenceIdeaHasThoughtAttribute (Sum.inl 112)).1 z).elim
            · exact ((occurrenceIdeaHasThoughtAttribute p).1 z).elim
        · exact edge.2.trans (by decide)
      have idp : p = Sum.inl 112 := by
        by_cases eq : p = Sum.inl 112
        · exact eq
        · unfold dualCausalIdeaMode at modeEq
          rw [if_neg eq] at modeEq
          split at modeEq
          · exact (by decide : occurrenceMode (Sum.inl 112) ≠ occurrenceMode (Sum.inl 109)) modeEq |>.elim
          · rename_i not109
            exact (not109 (occurrenceModeInjective modeEq)).elim
      rw [idp]
      rfl

theorem dualOccurrenceBothMindsReceiveOwnCausalImages :
    dualCausalOccurrenceVocabulary.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) false ∧
    dualCausalOccurrenceVocabulary.occurrenceRepresentedBy (Sum.inl 108) (112 : Nat) true ∧
    dualCausalOccurrenceVocabulary.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    dualCausalOccurrenceVocabulary.perceivesOccurrenceIdea (107 : Nat) (Sum.inl 108) ∧
    featureConceptualEdgeBase.causes (112 : Nat) (.existence (108 : Nat)) ∧
    featureConceptualEdgeBase.causes (dualCausalIdeaMode (Sum.inl 112))
      (.existence (occurrenceMode (Sum.inl 108))) := by
  exact ⟨.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl,rfl⟩,.inl (.inl ⟨.inl rfl,rfl⟩),.inr ⟨rfl,rfl⟩,
    dualOccurrenceBodilyEdge,.inl (.inl (.inr ⟨by decide,by decide⟩))⟩

private theorem dualDirectProfile (h x : Nat) :
    dualCausalOccurrenceVocabulary.directMindObject h x →
      (h = 3 ∧ x = 4) ∨ (h = 107 ∧ x = 112) := id

private theorem dualPrimaryProfile (h x : Nat) (i : IdeaCoordinate)
    (p : dualCausalOccurrenceVocabulary.primaryIdeaFor i h)
    (tag : featureConceptualEdgeBase.ideatum i = .existence x) :
    (h = 3 ∧ x = 4) ∨ (h = 107 ∧ x = 112) := by
  have hi := existenceTag i x tag
  rcases p with old | new
  · exact .inl ⟨old.2,Sum.inl.inj (hi.symm.trans old.1)⟩
  · exact .inr ⟨new.1,Sum.inl.inj (hi.symm.trans new.2)⟩

theorem dualCausalOccurrenceCore : dualCausalOccurrenceVocabulary.CoreLaws := by
  refine { dualConstitutionVocabularyCore with a4 := ?_, a5 := ?_ }
  · obtain ⟨h,x,a,b,hh,existsH,ne,first,second⟩ := featureRepairedPartIICore.a4
    exact ⟨h,x,a,b,.inl hh,existsH,ne,.inl first,.inl second⟩
  · intro h x human singular seen
    rcases seen with old | new
    · exact featureRepairedPartIICore.a5 h x old.1 singular old
    · obtain ⟨_,rfl⟩ := new
      exact .inl (compositeBodyAt 112 (by decide) rfl)

theorem dualCausalMindBodyBridges : MindBodyBridges dualCausalOccurrenceVocabulary := by
  constructor
  · intro h hh _
    rcases hh with eq | eq <;> subst h
    · refine ⟨(4 : Nat),(4 : Nat),Sum.inl 4,false,featureOwnBody,taggedFinite 4 (by decide),
        .inl ⟨rfl,rfl,.inl rfl⟩,rfl,.inl rfl,?_⟩
      intro i rep
      rcases rep with old | new
      · exact .inl (.inl ⟨.inl old.1,rfl⟩)
      · exact (by decide : (4 : Nat) ≠ 112) new.2.1 |>.elim
    · refine ⟨(112 : Nat),(108 : Nat),Sum.inl 112,true,compositeBodyAt 112 (by decide) rfl,
        taggedFinite 112 (by decide),.inr ⟨rfl,rfl,rfl⟩,rfl,.inr ⟨rfl,rfl⟩,?_⟩
      intro i rep
      rcases rep with old | new
      · exact (by decide : (112 : Nat) ≠ 4) old.2 |>.elim
      · exact .inr ⟨rfl,new.1⟩
  · intro h x b o i j p tag ne rep seen
    rcases dualPrimaryProfile h x j p tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases rep with ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩
    · exact ne rfl
    · rcases seen with (base | reflex) | added
      · rcases base.1 with eq | eq | eq | eq | eq <;> cases eq
      · rcases reflex.1 with eq | eq <;> cases eq
      · cases added.1
    · rcases seen with (base | reflex) | added
      · cases base.2
      · cases reflex.2
      · cases added.2
    · exact ne rfl
  · intro h j x primary tag _
    exact dualPrimaryProfile h x j primary tag
  · intro h x dir
    rcases dualDirectProfile h x dir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Sum.inl 4,.inl ⟨rfl,rfl⟩,rfl,taggedFinite 4 (by decide)⟩
    · exact ⟨Sum.inl 112,.inr ⟨rfl,rfl⟩,rfl,taggedFinite 112 (by decide)⟩
  · intro h b x y _ _ db dx ne _
    rcases dualDirectProfile h b db with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases dualDirectProfile _ x dx with ⟨hh,rfl⟩ | ⟨hh,rfl⟩
    · exact (ne rfl).elim
    · cases hh
    · cases hh
    · exact (ne rfl).elim
  · intro h b i aff _ _ _ p tag
    have eq := existenceTag i b tag
    rcases p with old | new
    · exact .inl ⟨old.2,Sum.inl.inj (eq.symm.trans old.1),old.1⟩
    · exact .inr ⟨new.1,Sum.inl.inj (eq.symm.trans new.2),new.2⟩

def dualIdeaSwap (i : IdeaCoordinate) : IdeaCoordinate :=
  if i = Sum.inl 112 then Sum.inl 109 else if i = Sum.inl 109 then Sum.inl 112 else i

private theorem dualIdeaModeAsSwap (i : IdeaCoordinate) :
    dualCausalIdeaMode i = occurrenceMode (dualIdeaSwap i) := by
  by_cases h : i = Sum.inl 112 <;> by_cases k : i = Sum.inl 109 <;>
    simp [dualCausalIdeaMode,dualIdeaSwap,h,k]

private theorem dualIdeaSwapInvolution (i : IdeaCoordinate) : dualIdeaSwap (dualIdeaSwap i) = i := by
  by_cases h : i = Sum.inl 112
  · subst i; decide
  · by_cases k : i = Sum.inl 109
    · subst i; decide
    · simp [dualIdeaSwap,h,k]

private theorem dualIdeaSwapSingular (i : IdeaCoordinate)
    (sg : ActualSingularIdea (M := featureConceptualEdgeBase) i) :
    ActualSingularIdea (M := featureConceptualEdgeBase) (dualIdeaSwap i) := by
  unfold dualIdeaSwap
  split
  · exact ⟨(109 : Nat),rfl,taggedFinite 109 (by decide)⟩
  · split
    · exact ⟨(112 : Nat),rfl,taggedFinite 112 (by decide)⟩
    · exact sg

theorem dualCausalFiniteIdeaBridges : FiniteIdeaBridges dualCausalOccurrenceVocabulary where
  b09ActualSingularIdeaHasFiniteFormalMode := by
    intro i sg
    change featureConceptualEdgeBase.FiniteDeterminate (dualCausalIdeaMode i)
    rw [dualIdeaModeAsSwap]
    exact featureJointFiniteIdeas.b09ActualSingularIdeaHasFiniteFormalMode _ (dualIdeaSwapSingular i sg)
  b09PriorFiniteThoughtStateHasIdeaBearer := by
    intro w i op p sg cause determined
    change featureConceptualEdgeBase.causes p.val.1 (.existence (dualCausalIdeaMode i)) at cause
    change featureConceptualEdgeBase.determinesThis p.val.1 (dualCausalIdeaMode i) op at determined
    rw [dualIdeaModeAsSwap] at cause determined
    obtain ⟨j,sj,mode⟩ := featureJointFiniteIdeas.b09PriorFiniteThoughtStateHasIdeaBearer
      w (dualIdeaSwap i) op p (dualIdeaSwapSingular i sg) cause determined
    refine ⟨dualIdeaSwap j,dualIdeaSwapSingular j sj,?_⟩
    change dualCausalIdeaMode (dualIdeaSwap j) = p.val.1
    rw [dualIdeaModeAsSwap,dualIdeaSwapInvolution]
    exact mode

theorem dualCausalInitialBridges : EthicaPartII.BridgeAxioms dualCausalOccurrenceVocabulary := by
  refine { featureRepairedPartIIInitialBridges with
    b01ThinkingHasAModalWitness := ?_
    b02SensedBodyHasAModalWitness := ?_
    b03ThoughtAndNatureConsequencesYieldComprehensiveCandidate := ?_
    b05ActualFormalIdeaIsAParticularThought := ?_ }
  · intro h _ human _
    rcases human with eq | eq <;> subst h
    · exact ⟨(3 : Nat),trivial,featureExplicitNonDivineMode 3 (by decide),by exact ⟨by decide,rfl⟩⟩
    · exact ⟨(107 : Nat),trivial,featureExplicitNonDivineMode 107 (by decide),by exact ⟨by decide,rfl⟩⟩
  · intro h x a seen
    rcases seen with old | new
    · exact featureRepairedPartIIInitialBridges.b02SensedBodyHasAModalWitness h x a old
    · obtain ⟨_,rfl,_⟩ := new
      exact ⟨trivial,featureExplicitNonDivineMode 112 (by decide),.inr (.inr ⟨by decide,rfl⟩)⟩
  · intro g a god attr ht power
    obtain ⟨i,full,through,mode⟩ :=
      featureRepairedPartIIInitialBridges.b03ThoughtAndNatureConsequencesYieldComprehensiveCandidate g a god attr ht power
    have eq : i = (Sum.inl 0 : IdeaCoordinate) := full.1
    subst i
    exact ⟨Sum.inl 0,full,through,mode⟩
  · intro i real
    have eq : dualCausalIdeaMode i = occurrenceMode (dualIdeaSwap i) := dualIdeaModeAsSwap i
    change featureConceptualEdgeBase.Exists (dualCausalIdeaMode i) at real
    change featureConceptualEdgeBase.Mode (dualCausalIdeaMode i) ∧
      featureConceptualEdgeEpisode.particularThought (dualCausalIdeaMode i)
    rw [eq]
    exact featureRepairedPartIIInitialBridges.b05ActualFormalIdeaIsAParticularThought (dualIdeaSwap i) (show featureConceptualEdgeBase.Exists (occurrenceMode (dualIdeaSwap i)) from eq ▸ real)

theorem dualCausalHumanOrigin : HumanEssenceBridges dualCausalOccurrenceVocabulary := by
  constructor
  · intro s ss _ w _
    have eq : (s : Nat) = (0 : Nat) := ss.1
    subst s
    exact .inr (by simp [dualPerson])
  · intro h _ real
    exact ⟨h,real,fun _ _ => ⟨id,id⟩⟩

theorem dualCausalConstitution : MindConstitutionBridges dualCausalOccurrenceVocabulary := by
  constructor
  · intro h s g a hp _ _ _ _ _ _ _
    rcases hp with eq | eq <;> subst h
    · exact ⟨Sum.inl 4,.inl ⟨rfl,rfl⟩,trivial⟩
    · exact ⟨Sum.inl 112,.inr ⟨rfl,rfl⟩,trivial⟩
  · intro h i primary _
    rcases primary with old | new
    · exact ⟨(4 : Nat),congrArg taggedIdeatum old.1,trivial⟩
    · exact ⟨(112 : Nat),congrArg taggedIdeatum new.2,trivial⟩
  · intro h i x _ p tag _ no
    rcases dualPrimaryProfile h x i p tag with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact (no (taggedFinite 4 (by decide))).elim
    · exact (no (taggedFinite 112 (by decide))).elim
  · intro h i x p tag stable w _
    rcases dualPrimaryProfile h x i p tag with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · obtain ⟨k,fk⟩ := (taggedFinite 4 (by decide)).2.2
      exact (stable.1 k fk).elim
    · obtain ⟨k,fk⟩ := (taggedFinite 112 (by decide)).2.2
      exact (stable.1 k fk).elim

theorem dualCausalMindPart : MindPartBridges dualCausalOccurrenceVocabulary := by
  constructor
  · intro h i x p tag _
    exact (dualPrimaryProfile h x i p tag).imp And.left And.left
  · intro _ _ _; exact Iff.rfl
  · intro h x o i j p primary tag rep _ _ _
    rcases dualPrimaryProfile h x j primary tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases rep with old | new
      · exact .inl (.inl ⟨.inl old.1,rfl⟩)
      · exact (by decide : (4 : Nat) ≠ 112) new.2.1 |>.elim
    · rcases rep with old | new
      · exact (by decide : (112 : Nat) ≠ 4) old.2 |>.elim
      · exact .inr ⟨rfl,new.1⟩

def dualThroughII13 : EthicaClosed.ThroughIIConstitution where
  toThroughII := {
    I := featureExtendedI
    II := ⟨⟨dualCausalOccurrenceVocabulary,dualCausalOccurrenceCore⟩,dualCausalInitialBridges⟩
    inherence := featureJointThroughII.inherence
    representation := featureJointThroughII.representation
    explanation := EthicaClosed.FormalExplanationLaws.attributeReading dualCausalOccurrenceVocabulary }
  humanOrigin := dualCausalHumanOrigin
  constitution := dualCausalConstitution
  partInIntellect := dualCausalMindPart
  finiteIdeas := dualCausalFiniteIdeaBridges
  occurrences := dualCausalOccurrenceBridges
  bodilyComposition := dualCausalMindBodyBridges

/-- Apply the same global theorem to every actual human in the two-subject model. -/
theorem dualII13ForEachActualHuman (h : Nat) (human : dualCausalOccurrenceVocabulary.human h) :
    ∃ b aff j, dualCausalOccurrenceVocabulary.Body b ∧ featureConceptualEdgeBase.FiniteDeterminate b ∧
      dualCausalOccurrenceVocabulary.sensedAffection h b aff ∧
      dualCausalOccurrenceVocabulary.primaryIdeaFor j h ∧
      featureConceptualEdgeBase.ideatum j = .existence b ∧
      dualCausalOccurrenceVocabulary.directMindObject h b ∧
      (∀ x, dualCausalOccurrenceVocabulary.directMindObject h x → x = b) :=
    EthicaPartII.Extended.II13 dualThroughII13.I dualThroughII13.II dualThroughII13.humanOrigin
      dualThroughII13.constitution dualThroughII13.partInIntellect dualThroughII13.finiteIdeas
      dualThroughII13.occurrences dualThroughII13.bodilyComposition h (0 : Nat) human trivial
      (mixedGodAt (O := Bool))

theorem dualII13ReturnsDifferentBodies :
    (∀ x, dualCausalOccurrenceVocabulary.directMindObject (3 : Nat) x → x = (4 : Nat)) ∧
    (∀ x, dualCausalOccurrenceVocabulary.directMindObject (107 : Nat) x → x = (112 : Nat)) ∧
    (4 : Nat) ≠ 112 := by
  obtain ⟨b,_,_,_,_,_,_,_,_,unique⟩ := dualII13ForEachActualHuman 3 (.inl rfl)
  obtain ⟨c,_,_,_,_,_,_,_,_,unique'⟩ := dualII13ForEachActualHuman 107 (.inr rfl)
  exact ⟨fun _ d => (unique _ d).trans (unique (4 : Nat) (.inl ⟨rfl,rfl⟩)).symm,
    fun _ d => (unique' _ d).trans (unique' (112 : Nat) (.inr ⟨rfl,rfl⟩)).symm,by decide⟩

/-- Keep existence causation and operation causation distinct:
each intermediate is related by an existing existence edge, but
the terminal edge must have an operation target, not an existence target. -/
inductive FiniteBodilyStimulusPath (M : EthicaPartI) (bodily : M.Thing → Prop) :
    M.Thing → M.Thing → M.Operation → Prop where
  | direct {c b o} : bodily c → bodily b → M.causes c (.operation b o) →
      FiniteBodilyStimulusPath M bodily c b o
  | mediated {c d b o} : bodily c → bodily d → M.causes c (.existence d) →
      FiniteBodilyStimulusPath M bodily d b o → FiniteBodilyStimulusPath M bodily c b o

theorem dualII13NoSameDirectNondivineStimulus (c : Nat) (o p : Bool) (nz : c ≠ 0)
    (left : featureConceptualEdgeBase.causes c (.operation (4 : Nat) o))
    (right : featureConceptualEdgeBase.causes c (.operation (112 : Nat) p)) : False := by
  change ((c = 0 ∨ (3 ≤ 4 ∧ c = 108)) ∨ (c = 4 ∧ 4 = 4 ∧ o = false)) ∨
    (4 = 4 ∧ o = true ∧ (c = 4 ∨ c = 120)) at left
  change ((c = 0 ∨ (3 ≤ 112 ∧ c = 116)) ∨ (c = 4 ∧ 112 = 4 ∧ p = false)) ∨
    (112 = 4 ∧ p = true ∧ (c = 4 ∨ c = 120)) at right
  rcases right with ((zero | ⟨_,rfl⟩) | ⟨_,bad,_⟩) | ⟨bad,_,_⟩
  · exact nz zero
  · rcases left with ((zero | ⟨_,eq⟩) | ⟨eq,_,_⟩) | ⟨_,_,eq | eq⟩ <;> omega
  · omega
  · omega

abbrev DualStimulus := FiniteBodilyStimulusPath featureConceptualEdgeBase dualCausalOccurrenceVocabulary.Body

theorem dualIII51SharedDistalStimulusAtCommonOperation :
    DualStimulus (120 : Nat) (4 : Nat) true ∧ DualStimulus (120 : Nat) (112 : Nat) true ∧
    dualCausalOccurrenceVocabulary.objectOccurrence (4 : Nat) true ∧
    dualCausalOccurrenceVocabulary.objectOccurrence (112 : Nat) true ∧
    ¬ featureConceptualEdgeBase.causes (120 : Nat) (.operation (112 : Nat) true) := by
  have ext120 : dualCausalOccurrenceVocabulary.Body (120 : Nat) := compositeBodyAt 120 (by decide) rfl
  have mid116 : dualCausalOccurrenceVocabulary.Body (116 : Nat) := compositeBodyAt 116 (by decide) rfl
  have own112 : dualCausalOccurrenceVocabulary.Body (112 : Nat) := compositeBodyAt 112 (by decide) rfl
  refine ⟨.direct ext120 featureOwnBody (.inr ⟨rfl,rfl,.inr rfl⟩),
    .mediated (d := (116 : Nat)) ext120 mid116 (.inl (.inl (.inr ⟨by decide,rfl⟩)))
      (.direct mid116 own112 (.inl (.inl (.inr ⟨by decide,rfl⟩)))),
    .inl rfl,.inr ⟨rfl,rfl⟩,?_⟩
  intro no
  exact dualII13NoSameDirectNondivineStimulus 120 true true (by decide)
    (.inr ⟨rfl,rfl,.inr rfl⟩) no

def dualIII51State (h : Nat) (t : Bool) : Nat :=
  if h = 107 then 112 else if t then 4 else 8

def dualIII51DistinctReadout : EthicaPartIII.InteractionVariation featureConceptualEdgeBase :=
  ⟨dualIII51State,fun (object state : Nat) =>
    if object = 120 then (if state = 4 then 1 else -1) else 0⟩

def dualIII51EqualReadout : EthicaPartIII.InteractionVariation featureConceptualEdgeBase :=
  ⟨dualIII51State,fun _ _ => 0⟩

/-- The controls use the same subjects, object and bodily profiles.
The false-time profile is not a verified earlier occurrence of the
same operation; it is only used to test the comparison rule. -/
theorem dualIII51ContrastIsNotDeterminedByTheCausalPath :
    DualStimulus (120 : Nat) (4 : Nat) true ∧ DualStimulus (120 : Nat) (112 : Nat) true ∧
    dualCausalOccurrenceVocabulary.directMindObject (3 : Nat) (4 : Nat) ∧
    dualCausalOccurrenceVocabulary.directMindObject (107 : Nat) (112 : Nat) ∧
    dualIII51DistinctReadout.bodilyState (3 : Nat) true ≠ dualIII51DistinctReadout.bodilyState (107 : Nat) true ∧
    dualIII51DistinctReadout.response (3 : Nat) (120 : Nat) true ≠ dualIII51DistinctReadout.response (107 : Nat) (120 : Nat) true ∧
    dualIII51EqualReadout.response (3 : Nat) (120 : Nat) true = dualIII51EqualReadout.response (107 : Nat) (120 : Nat) true := by
  obtain ⟨direct,indirect,_,_,_⟩ := dualIII51SharedDistalStimulusAtCommonOperation
  exact ⟨direct,indirect,.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,by change (4 : Nat) ≠ 112; decide,by decide,rfl⟩

/-- The shared access is a new explicit condition on just two tags.
Sharing a referent does not turn the essence tag into the existence
tag, and neither tag is one of the existing bodily occurrence images. -/
def dualDivineAccess (h : Nat) (i : IdeaCoordinate) : Prop :=
  dualPerson h ∧ (i = Sum.inl 0 ∨ i = Sum.inr 0)

def dualDivineVocabulary : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { dualCausalOccurrenceVocabulary with
    divineIdeaQuaMind i (h : Nat) := dualCausalOccurrenceVocabulary.divineIdeaQuaMind i h ∨ dualDivineAccess h i
    perceivesOccurrenceIdea (h : Nat) i := dualCausalOccurrenceVocabulary.perceivesOccurrenceIdea h i ∨ dualDivineAccess h i }

private theorem dualDivineAccessNotBodily (h b : Nat) (i : IdeaCoordinate) (o : Bool)
    (rep : dualCausalOccurrenceVocabulary.occurrenceRepresentedBy i b o) :
    ¬ dualDivineAccess h i := by
  intro shared
  rcases rep with old | new
  · rcases shared.2 with x | x
    · exact (by decide : (Sum.inl 8 : IdeaCoordinate) ≠ Sum.inl 0) (old.1.symm.trans x)
    · exact Sum.noConfusion (old.1.symm.trans x)
  · rcases shared.2 with x | x
    · exact (by decide : (Sum.inl 108 : IdeaCoordinate) ≠ Sum.inl 0) (new.1.symm.trans x)
    · exact Sum.noConfusion (new.1.symm.trans x)

theorem dualDivineAccessPreservesBodilyPerception (h b : Nat) (i : IdeaCoordinate) (o : Bool)
    (rep : dualCausalOccurrenceVocabulary.occurrenceRepresentedBy i b o) :
    (dualDivineVocabulary.perceivesOccurrenceIdea h i ↔
      dualCausalOccurrenceVocabulary.perceivesOccurrenceIdea h i) ∧
    (dualDivineVocabulary.divineIdeaQuaMind i h ↔
      dualCausalOccurrenceVocabulary.divineIdeaQuaMind i h) :=
  ⟨⟨fun seen => seen.resolve_right (dualDivineAccessNotBodily h b i o rep),Or.inl⟩,
    ⟨fun qua => qua.resolve_right (dualDivineAccessNotBodily h b i o rep),Or.inl⟩⟩

theorem dualDivineMindBodyBridges : MindBodyBridges dualDivineVocabulary := by
  refine { dualCausalMindBodyBridges with
    b13SensedBodySample := ?_
    b13DifferentPrimaryObjectExcludesQuaMind := ?_
    b13DistinctObjectHasPerceptuallyDisallowedEffect := ?_ }
  · intro h hh real
    obtain ⟨b,a,j,o,body,fin,sense,tag,occ,seen⟩ :=
      dualCausalMindBodyBridges.b13SensedBodySample h hh real
    exact ⟨b,a,j,o,body,fin,sense,tag,occ,fun i rep => .inl (seen i rep)⟩
  · intro h x b o i j primary tag ne rep seen
    exact dualCausalMindBodyBridges.b13DifferentPrimaryObjectExcludesQuaMind h x b o i j
      primary tag ne rep ((dualDivineAccessPreservesBodilyPerception h b i o rep).2.mp seen)
  · intro h b x y hh body db dx ne effect
    obtain ⟨o,occ,fin,seen,noBody,noThought⟩ :=
      dualCausalMindBodyBridges.b13DistinctObjectHasPerceptuallyDisallowedEffect h b x y hh body db dx ne effect
    exact ⟨o,occ,fin,fun i rep knows => seen i rep
      ((dualDivineAccessPreservesBodilyPerception h x i o rep).1.mp knows),noBody,noThought⟩

theorem dualDivineMindPart : MindPartBridges dualDivineVocabulary := by
  refine { dualCausalMindPart with
    b11cQuaMindSupportsPerception := ?_
    b12SameObjectPredecessorFixesMindQualification := ?_ }
  · intro _ _ _; exact Iff.rfl
  · intro h x o i j p primary tag rep conn prev edge
    exact .inl (dualCausalMindPart.b12SameObjectPredecessorFixesMindQualification
      h x o i j p primary tag rep conn prev edge)

theorem dualDivineCore : dualDivineVocabulary.CoreLaws :=
  ⟨dualCausalOccurrenceCore.d2,dualCausalOccurrenceCore.d3,dualCausalOccurrenceCore.d5,
    dualCausalOccurrenceCore.d6,dualCausalOccurrenceCore.a1,dualCausalOccurrenceCore.a2,
    dualCausalOccurrenceCore.a3,dualCausalOccurrenceCore.a4,dualCausalOccurrenceCore.a5⟩

def dualDivineThroughII13 : EthicaClosed.ThroughIIConstitution where
  toThroughII := { dualThroughII13.toThroughII with
    II := ⟨⟨dualDivineVocabulary,dualDivineCore⟩,⟨dualCausalInitialBridges.b01ThinkingHasAModalWitness,
      dualCausalInitialBridges.b01DifferentThoughtsShareAttribute,
      dualCausalInitialBridges.b02SensedBodyHasAModalWitness,
      dualCausalInitialBridges.b02DifferentExtendedModesShareAttribute,
      dualCausalInitialBridges.b03ThoughtAndNatureConsequencesYieldComprehensiveCandidate,
      dualCausalInitialBridges.b04ComprehensiveIdeaInActualIntellect,
      dualCausalInitialBridges.b04ComprehensiveScopeIsFixed,
      dualCausalInitialBridges.b04SameComprehensiveContentSeparatesIdeaTokens,
      dualCausalInitialBridges.b05ActualFormalIdeaIsAParticularThought,
      dualCausalInitialBridges.b06AssignedAttributeCorrespondsToConcept,
      dualCausalInitialBridges.b06SelfConceivedAttributeExcludesOtherAttributeFromMode,
      dualCausalInitialBridges.b06AttributedModeHasFormalCauseQuaAttribute,
      dualCausalInitialBridges.b06AttributedCauseControlsAttributeOfConcept,
      dualCausalInitialBridges.b07AlignedKnowledgeYieldsIdeaOrder,
      dualCausalInitialBridges.b07IdeaOrderReflectsCausation⟩⟩
    explanation := EthicaClosed.FormalExplanationLaws.attributeReading dualDivineVocabulary }
  humanOrigin := ⟨dualCausalHumanOrigin.b10SubstantialNecessitySurvivesIntrinsicRestriction,
      dualCausalHumanOrigin.b10cActualHumanHasEssenceRepresentative⟩
  constitution := ⟨dualCausalConstitution.b11PriorIdeasConstituteActualMind,
      dualCausalConstitution.b11ActualPrimaryIdeaHasExistenceIdeatum,
      dualCausalConstitution.b11NonsingularActualObjectNeedsAttributeRoute,
      dualCausalConstitution.b11PrimaryStableInfiniteObjectSupportsIntrinsicHumanExistence⟩
  partInIntellect := dualDivineMindPart
  finiteIdeas := ⟨dualCausalFiniteIdeaBridges.b09ActualSingularIdeaHasFiniteFormalMode,
      dualCausalFiniteIdeaBridges.b09PriorFiniteThoughtStateHasIdeaBearer⟩
  occurrences := ⟨dualCausalOccurrenceBridges.b09cComprehensiveIdeaCoversFormallyOperatingOccurrence,
      dualCausalOccurrenceBridges.b09cOccurrenceHasCausalTarget,
      dualCausalOccurrenceBridges.b09cCausalEdgeAndFormalPredecessorAlign⟩
  bodilyComposition := dualDivineMindBodyBridges

theorem dualDivineCoreStillGivesUniqueBodilyObject (h : Nat) (human : dualPerson h) :
    ∃ b, dualDivineVocabulary.Body b ∧ dualDivineVocabulary.directMindObject h b ∧
      ∀ x, dualDivineVocabulary.directMindObject h x → x = b := by
  obtain ⟨b,_,body,_,_,_,own,unique,_⟩ :=
    dualDivineThroughII13.II13 h (0 : Nat) human trivial (mixedGodAt (O := Bool))
  exact ⟨b,body,own,unique⟩

theorem dualIV36SameDivineReferentDistinctAdequateAspects :
    (3 : Nat) ≠ 107 ∧
    ∃ i j : IdeaCoordinate, i ≠ j ∧
      featureConceptualEdgeBase.ideatum i = .existence (0 : Nat) ∧
      featureConceptualEdgeBase.ideatum j = .essence (0 : Nat) ∧
      dualDivineVocabulary.comprehensiveIdeaOf i (0 : Nat) ∧
      featureConceptualEdgeBase.ExistsNecessarily (dualDivineVocabulary.ideaMode i) ∧
      dualDivineVocabulary.AdequateIdea i ∧ dualDivineVocabulary.AdequateIdea j ∧
      (∀ h : Nat, dualPerson h →
        dualDivineVocabulary.perceivesOccurrenceIdea h i ∧ dualDivineVocabulary.perceivesOccurrenceIdea h j) := by
  obtain ⟨root,full,necess,_⟩ := dualDivineThroughII13.toThroughII.II03 (0 : Nat) (mixedGodAt (O := Bool))
  have e : root = (Sum.inl 0 : IdeaCoordinate) := full.1
  subst root
  have ai := (compositeAdequacyIffNotFragmentary (Sum.inl 0)).mpr (by simp [compositeFragmentaryInput])
  have aj := (compositeAdequacyIffNotFragmentary (Sum.inr 0)).mpr (by simp [compositeFragmentaryInput])
  exact ⟨by decide,Sum.inl 0,Sum.inr 0,by decide,rfl,rfl,full,necess,ai,aj,
    fun _ h => ⟨.inr ⟨h,.inl rfl⟩,.inr ⟨h,.inr rfl⟩⟩⟩

theorem dualExistenceIdeaUniquenessIsAnEncodingChoice (i j : IdeaCoordinate) (g : Nat)
    (ri : featureConceptualEdgeBase.ideatum i = .existence g)
    (rj : featureConceptualEdgeBase.ideatum j = .existence g) : i = j :=
  (existenceTag i g ri).trans (existenceTag j g rj).symm

/-- Admissible cognitive goods on this restricted reading are the
actual formal ideas that a given mind perceives with all intrinsic
marks. General bodily/instrumental goodness is not identified with
this subclass. The comparison uses kinds of objects, not counts of
ideas or numerical degrees of enjoyment. -/
def dualCognitiveGood (h : Nat) (i : IdeaCoordinate) : Prop :=
  dualDivineVocabulary.perceivesOccurrenceIdea h i ∧
  featureConceptualEdgeBase.Exists (dualDivineVocabulary.ideaMode i) ∧
  dualDivineVocabulary.AdequateIdea i

def dualCognitiveAtMost (i j : IdeaCoordinate) : Prop :=
  featureConceptualEdgeBase.Substance
      (featureConceptualEdgeBase.TargetBearer (featureConceptualEdgeBase.ideatum i)) →
    featureConceptualEdgeBase.Substance
      (featureConceptualEdgeBase.TargetBearer (featureConceptualEdgeBase.ideatum j))

def dualHighestCognitiveGood (h g : Nat) (i : IdeaCoordinate) : Prop :=
  featureConceptualEdgeBase.ideatum i = .existence g ∧ dualCognitiveGood h i ∧
    ∀ j, dualCognitiveGood h j → dualCognitiveAtMost j i

theorem dualIV36SharedGreatestCognitiveGood (g : Nat) (god : featureConceptualEdgeBase.God g) :
    ∃ i : IdeaCoordinate, ∀ h : Nat, dualPerson h → dualHighestCognitiveGood h g i := by
  obtain ⟨i,full,necessary,_⟩ := dualDivineThroughII13.toThroughII.II03 g god
  have ir : i = (Sum.inl 0 : IdeaCoordinate) := full.1
  have gz : g = (0 : Nat) := full.2
  subst i; subst g
  have actual := necessary _ featureExtendedI.property.b13ActualCaseAdmissible
  have adequate := (compositeAdequacyIffNotFragmentary (Sum.inl 0)).mpr (by simp [compositeFragmentaryInput])
  refine ⟨Sum.inl 0,fun h human => ⟨rfl,⟨.inr ⟨human,.inl rfl⟩,actual,adequate⟩,?_⟩⟩
  intro _ _ _
  exact god.1

/-- Once each actual mind has the same admissible object as a
greatest cognitive good, they can hold the two warrants together.
The additional cognitive candidates available to each need not
be the same. This does not compare experienced intensities. -/
theorem dualIV36JointWarrantDoesNotEqualizeCognitiveBreadth :
    ∃ i q : IdeaCoordinate,
      dualHighestCognitiveGood (3 : Nat) (0 : Nat) i ∧
      dualHighestCognitiveGood (107 : Nat) (0 : Nat) i ∧
      dualCognitiveGood (3 : Nat) q ∧ ¬ dualCognitiveGood (107 : Nat) q := by
  obtain ⟨i,top⟩ := dualIV36SharedGreatestCognitiveGood 0 (mixedGodAt (O := Bool))
  let q : IdeaCoordinate := Sum.inr 4
  have adequately := (compositeAdequacyIffNotFragmentary q).mpr (by simp [q,compositeFragmentaryInput])
  refine ⟨i,q,top 3 (.inl rfl),top 107 (.inr rfl),⟨?_,trivial,adequately⟩,?_⟩
  · exact .inl (.inl (.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩))
  · intro good
    rcases good.1 with old | shared
    · rcases old with (base | reflex) | added
      · exact (by decide : (107 : Nat) ≠ 3) base.2
      · exact (by decide : (107 : Nat) ≠ 3) reflex.2
      · exact Sum.noConfusion added.2
    · rcases shared.2 with same | same
      · exact Sum.noConfusion same
      · exact (by decide : (4 : Nat) ≠ 0) (Sum.inr.inj same)

/-- A plan connects an independently verified rational deed to its
beneficiary and intended good. It is topical, not a claim that the
beneficiary is already rational, learns, or takes any action. -/
def DualConcernFromPlan (targeted : Nat → Nat → IdeaCoordinate → Nat → Prop)
    (h k : Nat) (i : IdeaCoordinate) : Prop :=
  ∃ e : Nat, compositePractical.reasonDirects h e ∧ targeted h k i e

def dualIV37SelectedPlan (h k : Nat) (i : IdeaCoordinate) (e : Nat) : Prop :=
  h = 3 ∧ k = 107 ∧ i = Sum.inl 0 ∧ e = 106

theorem dualIV37ConcernDoesNotRequireRecipientActingFromReason :
    dualHighestCognitiveGood (3 : Nat) (0 : Nat) (Sum.inl 0) ∧
    dualHighestCognitiveGood (107 : Nat) (0 : Nat) (Sum.inl 0) ∧
    (∀ e : Nat, ¬ compositePractical.reasonDirects (107 : Nat) e) ∧
    DualConcernFromPlan dualIV37SelectedPlan 3 107 (Sum.inl 0) ∧
    ¬ DualConcernFromPlan (fun _ _ _ _ => False) 3 107 (Sum.inl 0) := by
  obtain ⟨i,top⟩ := dualIV36SharedGreatestCognitiveGood 0 (mixedGodAt (O := Bool))
  have id : i = (Sum.inl 0 : IdeaCoordinate) :=
    existenceTag i 0 (top 3 (.inl rfl)).1
  subst i
  refine ⟨top 3 (.inl rfl),top 107 (.inr rfl),?_,
    ⟨106,compositeActualIV23IV24DistinctPracticalOrigins.2.2.1,rfl,rfl,rfl,rfl⟩,?_⟩
  · intro e reason
    exact (by decide : (107 : Nat) ≠ 3) reason.1
  · rintro ⟨_,_,impossible⟩
    exact impossible

/-- Different comparanda, a named person and good, and independent
monotone contributions. This never converts knowledge into
enjoyment, or enjoyment into a new act of benevolence. -/
theorem dualIV37KnowledgeAndEnjoymentOrdersStaySeparate
    (own : DualConcernFromPlan dualIV37SelectedPlan 3 107 (Sum.inl 0))
    (impactOfKnowledge impactOfEnjoyment desire : Nat → Nat)
    (kmono : ∀ a b, a < b → impactOfKnowledge a < impactOfKnowledge b)
    (jmono : ∀ a b, a < b → impactOfEnjoyment a < impactOfEnjoyment b)
    (dmono : ∀ a b, a < b → desire a < desire b) :
    DualConcernFromPlan dualIV37SelectedPlan 3 107 (Sum.inl 0) ∧
    (∀ a b, a < b → desire (impactOfKnowledge a) < desire (impactOfKnowledge b)) ∧
    (∀ c d, c < d → desire (impactOfEnjoyment c) < desire (impactOfEnjoyment d)) :=
  ⟨own,fun _ _ less => EthicaClosed.ThroughIIIEmbodied.III37 impactOfKnowledge desire kmono dmono less,
    fun _ _ less => EthicaClosed.ThroughIIIEmbodied.III37 impactOfEnjoyment desire jmono dmono less⟩

/-- A common adequate object does not collapse the two causal
bearers. The second profile's finite product is in thought; its
production is witnessed at the same operation tag selected for
the comparison, but no inference that this product is useful is
built into the profile. -/
theorem dualIV35FiniteThoughtProductOnSharedCognitiveProfile :
    dualCognitiveGood (3 : Nat) (Sum.inl 0) ∧
    dualCognitiveGood (107 : Nat) (Sum.inl 0) ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    featureConceptualEdgeBase.FiniteDeterminate (103 : Nat) ∧
    featureConceptualEdgeBase.ofAttribute (107 : Nat) (2 : Nat) ∧
    featureConceptualEdgeBase.ofAttribute (103 : Nat) (2 : Nat) ∧
    featureConceptualEdgeBase.causes (107 : Nat) (.operation (103 : Nat) true) ∧
    featureConceptualEdgeBase.determinesThis (107 : Nat) (103 : Nat) true :=
  by
    obtain ⟨i,top⟩ := dualIV36SharedGreatestCognitiveGood 0 (mixedGodAt (O := Bool))
    have eq := existenceTag i 0 (top 3 (.inl rfl)).1
    subst i
    exact ⟨(top 3 (.inl rfl)).2.1,(top 107 (.inr rfl)).2.1,
      compositeActualIV23IV24DistinctPracticalOrigins.2.2.1,
      taggedFinite 103 (by decide),⟨by decide,rfl⟩,⟨by decide,rfl⟩,
      .inl (.inl (.inr ⟨by decide,rfl⟩)),.inr ⟨by decide,rfl⟩⟩

theorem dualIV35ThoughtProductCannotServeAsDirectBodilyOperationSource (o : Bool) :
    ¬ featureConceptualEdgeBase.causes (103 : Nat) (.operation (4 : Nat) o) := by
  intro edge
  change (((103 : Nat) = 0 ∨ (3 ≤ 4 ∧ 103 = 108)) ∨ (103 = 4 ∧ 4 = 4 ∧ o = false)) ∨
    (4 = 4 ∧ o = true ∧ (103 = 4 ∨ 103 = 120)) at edge
  rcases edge with ((eq | ⟨_,eq⟩) | ⟨eq,_,_⟩) | ⟨_,_,eq | eq⟩ <;> omega

theorem dualIV35NoBodilyEvaluationWitnessForThisProduct :
    ¬ ∃ b o, dualDivineVocabulary.directMindObject (3 : Nat) b ∧
      dualDivineVocabulary.objectOccurrence b o ∧
      featureConceptualEdgeBase.causes (103 : Nat) (.operation b o) := by
  rintro ⟨b,o,own,_,source⟩
  have uniq := dualII13ReturnsDifferentBodies.1 b own
  subst b
  exact dualIV35ThoughtProductCannotServeAsDirectBodilyOperationSource o source

/-- Each route carries the same actor, operation and product. The
body route preserves a typed bodily-operation witness; the cognitive
route uses a perceived adequate idea, not a dummy bodily effect.
These form a sum of possible warrants, not a transfer of nature from
a result to its producer. -/
inductive DualScopedProductWarrant (h x : Nat) (o : Bool) : Prop where
  | bodily {b : Nat} : dualDivineVocabulary.directMindObject h b →
      dualDivineVocabulary.objectOccurrence b o →
      featureConceptualEdgeBase.causes x (.operation b o) →
      DualScopedProductWarrant h x o
  | cognitive {i : IdeaCoordinate} : dualCognitiveGood h i →
      dualDivineVocabulary.ideaMode i = x →
      featureConceptualEdgeBase.DeterminateIn featureConceptualEdgeBase.actualCase x o →
      DualScopedProductWarrant h x o

theorem dualIV35BothTypedWarrantsAreInhabitedWithoutIdentification :
    DualScopedProductWarrant 3 4 true ∧
    DualScopedProductWarrant 3 (dualCausalIdeaMode (Sum.inl 0)) true ∧
    ¬ featureConceptualEdgeBase.causes (dualCausalIdeaMode (Sum.inl 0)) (.operation (4 : Nat) true) := by
  refine ⟨.bodily (b := 4) (.inl ⟨rfl,rfl⟩) (.inl rfl) (.inr ⟨rfl,rfl,.inl rfl⟩),
    .cognitive (i := Sum.inl 0) dualIV35FiniteThoughtProductOnSharedCognitiveProfile.1 rfl trivial,?_⟩
  intro edge
  change (((203 : Nat) = 0 ∨ (3 ≤ 4 ∧ 203 = 108)) ∨ (203 = 4 ∧ 4 = 4 ∧ true = false)) ∨
    (4 = 4 ∧ true = true ∧ (203 = 4 ∨ 203 = 120)) at edge
  rcases edge with ((eq | ⟨_,eq⟩) | ⟨eq,_,_⟩) | ⟨_,_,eq | eq⟩ <;> omega

/-- The actual effect108 of body112 is now a bodily modification on
the two-person vocabulary. Mental realization is a different field
and does not make effect108 into a mental action. -/
def dualAffect : EthicaPartIII.Vocabulary dualDivineVocabulary where
  causallyContributes := compositeAffect.causallyContributes
  clearFromCauseAlone := compositeAffect.clearFromCauseAlone
  effectIn := compositeAffect.effectIn
  isBodilyModificationOf (e b : Nat) := compositeAffect.isBodilyModificationOf e b ∨
    (e = 108 ∧ b = 112)
  ideaOfModification := compositeAffect.ideaOfModification
  capacityAt := compositeAffect.capacityAt
  supportsExercise := compositeAffect.supportsExercise
  impedesExercise := compositeAffect.impedesExercise
  bodilyChangeBetween := compositeAffect.bodilyChangeBetween
  preservesTrace := compositeAffect.preservesTrace
  preservesImage := compositeAffect.preservesImage

def dualConatus : EthicaPartIII.ConatusVocabulary dualAffect where
  remainsWithin := compositeConatus.remainsWithin
  destroys := compositeConatus.destroys
  definitionAffirmsNature := compositeConatus.definitionAffirmsNature
  cooccursInBearer := compositeConatus.cooccursInBearer
  opposes := compositeConatus.opposes
  tendsToPersist := compositeConatus.tendsToPersist
  effectOfActualEssence := compositeConatus.effectOfActualEssence
  effectOfPersistence := compositeConatus.effectOfPersistence

theorem dualConatusLaws : dualConatus.ConatusBridges :=
  ⟨compositeConatusLaws.b04DefinitionAffirms, compositeConatusLaws.b04AffirmationPrecludesInternalDestruction,
    compositeConatusLaws.b05CooccurringDestroyerWouldDestroyFromWithin, compositeConatusLaws.b06RepelsWhatWouldDestroy,
    compositeConatusLaws.b06PowerInOppositionManifestsPersistence,
    compositeConatusLaws.b07ActualEssenceIdentifiesEffectsOfThisNature,
    compositeConatusLaws.b07PowerWithThisDeterminateNatureHasSameEffect⟩

def dualPersistenceLaws : EthicaPartIII.PersistenceBridges dualConatus where
  intrinsicTerminationAt := compositePersistenceLaws.intrinsicTerminationAt
  destructionByTime := compositePersistenceLaws.destructionByTime
  b08FixedIntrinsicEndRequiresInternalDestroyer := compositePersistenceLaws.b08FixedIntrinsicEndRequiresInternalDestroyer
  b08AbsentLaterNeedsDestruction := compositePersistenceLaws.b08AbsentLaterNeedsDestruction

private theorem dual107QuaAdequate {i : IdeaCoordinate}
    (qua : dualDivineVocabulary.divineIdeaQuaMind i (107 : Nat)) :
    ¬ compositeFragmentaryInput i := by
  rcases qua with ((base | reflex) | identified) | shared
  · exact ((by decide : (107 : Nat) ≠ 3) base.2).elim
  · exact ((by decide : (107 : Nat) ≠ 3) reflex.2).elim
  · rw [identified.2]
    simp [compositeFragmentaryInput]
  · rcases shared.2 with eq | eq <;> rw [eq] <;> simp [compositeFragmentaryInput]

private theorem dual111Follows107 :
    featureConceptualEdgeBase.EffectFollowsFromNature (107 : Nat) (111 : Nat) :=
  .inr ⟨rfl,.inr ⟨by decide,rfl⟩⟩

def dualScopedAgency : EthicaClosed.ScopedAgencyLaws dualAffect where
  mentalRealization h i f e :=
    (h = (3 : Nat) ∧ featureConceptualEdgeBase.EffectFollowsFromNature (dualCausalIdeaMode i) f ∧
      ((¬ compositeFragmentaryInput i ∧ e = (106 : Nat)) ∨
       (compositeFragmentaryInput i ∧ e = (5 : Nat)))) ∨
    (h = (107 : Nat) ∧ featureConceptualEdgeBase.EffectFollowsFromNature (dualCausalIdeaMode i) f ∧
      ¬ compositeFragmentaryInput i ∧ e = (111 : Nat))
  adequateScope _ i := ¬ compositeFragmentaryInput i
  widenedScope _ i := compositeFragmentaryInput i
  perceptIsActual _ _ _ := trivial
  realizeFormalEffect := by
    intro h i f qua formal
    have who : dualPerson h := by
      rcases qua with ((base | reflex) | second) | shared
      · exact .inl base.2
      · exact .inl reflex.2
      · exact .inr second.1
      · exact shared.1
    rcases who with rfl | rfl
    · classical
      by_cases bad : compositeFragmentaryInput i
      · exact ⟨(5 : Nat),.inl ⟨rfl,formal,.inr ⟨bad,rfl⟩⟩⟩
      · exact ⟨(106 : Nat),.inl ⟨rfl,formal,.inl ⟨bad,rfl⟩⟩⟩
    · exact ⟨(111 : Nat),.inr ⟨rfl,formal,dual107QuaAdequate qua,rfl⟩⟩
  sufficientScope _ i _ adequate := (compositeAdequacyIffNotFragmentary i).mp adequate
  insufficientScope _ i _ no := Classical.byContradiction
    (fun intact => no ((compositeAdequacyIffNotFragmentary i).mpr intact))
  adequateRealization := by
    intro h i f e realized intact
    rcases realized with ⟨rfl,_,kind⟩ | ⟨rfl,_,_,rfl⟩
    · have target := (kind.resolve_right (fun p => intact p.1)).2
      subst e
      exact compositeActualII40AndIII01Scope.2.1
    · exact ⟨dual111Follows107,.inl dual111Follows107,dual111Follows107⟩
  partialRealization := by
    intro h i f e realized bad
    rcases realized with ⟨rfl,_,kind⟩ | ⟨_,_,intact,_⟩
    · have target := (kind.resolve_left (fun p => p.1 bad)).2
      subst e
      exact compositeActualII40AndIII01Scope.2.2.1
    · exact (intact bad).elim

def dualThroughIIIAgency : EthicaClosed.ThroughIIIAgency where
  toThroughIIIPersistence := {
    toThroughII := dualDivineThroughII13.toThroughII
    affect := dualAffect
    conatus := dualConatus
    conatusLaws := dualConatusLaws
    duration := dualPersistenceLaws }
  agency := dualScopedAgency
  individuals := dualDivineThroughII13.humanOrigin
  constitution := dualDivineThroughII13.constitution
  mentalPart := dualDivineThroughII13.partInIntellect

private theorem dualIIIAgencyWitness (h : Nat) (i : IdeaCoordinate) (human : dualPerson h)
    (seen : dualDivineVocabulary.perceivesOccurrenceIdea h i) :
    ∃ e : Nat, dualScopedAgency.causedThroughIdea h i e ∧
      (dualDivineVocabulary.AdequateIdea i → dualAffect.Acts h e) ∧
      (¬ dualDivineVocabulary.AdequateIdea i → dualAffect.Suffers h e) := by
  obtain ⟨⟨e,cause⟩,law⟩ := dualThroughIIIAgency.III01 h i human trivial seen
  exact ⟨e,cause,law e cause⟩

theorem dualIII01FirstActionAndPassionWithSecondAction :
    dualScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) ∧ dualAffect.Acts (3 : Nat) (106 : Nat) ∧
    dualScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 8) (5 : Nat) ∧ dualAffect.Suffers (3 : Nat) (5 : Nat) ∧
    dualScopedAgency.causedThroughIdea (107 : Nat) (Sum.inl 108) (111 : Nat) ∧ dualAffect.Acts (107 : Nat) (111 : Nat) ∧
    dualAffect.Affect (112 : Nat) (108 : Nat) (Sum.inl 108) false true := by
  have seen₁ : dualDivineVocabulary.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    .inl (.inl (.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩))
  have seen₂ : dualDivineVocabulary.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) :=
    .inl dualOccurrenceBothMindsReceiveOwnCausalImages.2.2.1
  have seen₃ : dualDivineVocabulary.perceivesOccurrenceIdea (107 : Nat) (Sum.inl 108) :=
    .inl dualOccurrenceBothMindsReceiveOwnCausalImages.2.2.2.1
  have ok₃ : dualDivineVocabulary.AdequateIdea (Sum.inl 108) :=
    (compositeAdequacyIffNotFragmentary _).mpr (by simp [compositeFragmentaryInput])
  have bad₂ : ¬ dualDivineVocabulary.AdequateIdea (Sum.inl 8) :=
    fun ok => (compositeAdequacyIffNotFragmentary _).mp ok (.inr rfl)
  obtain ⟨a,ca,act,_⟩ := dualIIIAgencyWitness 3 (Sum.inr 4) (.inl rfl) seen₁
  obtain ⟨b,cb,_,pass⟩ := dualIIIAgencyWitness 3 (Sum.inl 8) (.inl rfl) seen₂
  obtain ⟨c,cc,act',_⟩ := dualIIIAgencyWitness 107 (Sum.inl 108) (.inr rfl) seen₃
  have ea : a = (106 : Nat) := by
    obtain ⟨_,_,real⟩ := ca
    rcases real with ⟨_,_,(yes | no)⟩ | ⟨wrong,_,_,_⟩
    · exact yes.2
    · exact ((compositeAdequacyIffNotFragmentary _).mp compositeCommonSeedAdequate no.1).elim
    · exact (by decide : (3 : Nat) ≠ 107) wrong |>.elim
  have eb : b = (5 : Nat) := by
    obtain ⟨_,_,real⟩ := cb
    rcases real with ⟨_,_,(yes | no)⟩ | ⟨wrong,_,_,_⟩
    · exact (yes.1 (.inr rfl)).elim
    · exact no.2
    · exact (by decide : (3 : Nat) ≠ 107) wrong |>.elim
  have ec : c = (111 : Nat) := by
    obtain ⟨_,_,real⟩ := cc
    rcases real with ⟨wrong,_,_⟩ | ⟨_,_,_,yes⟩
    · exact (by decide : (107 : Nat) ≠ 3) wrong |>.elim
    · exact yes
  subst a; subst b; subst c
  exact ⟨ca,act compositeCommonSeedAdequate,cb,pass bad₂,cc,act' ok₃,
    ⟨.inr ⟨rfl,rfl⟩,.inl (by decide),rfl⟩⟩

def dualRetainedDerivation : DerivationBridges dualDivineVocabulary where
  followsInMind := compositeActualDerivation.followsInMind
  followsQuaMind := compositeActualDerivation.followsQuaMind
  b40ScopedDerivation _ _ _ d _ := d
  b40ConclusionRemainsInMind _ _ _ d :=
    .inl (.inl (compositeActualDerivation.b40ConclusionRemainsInMind _ _ _ d))
  b40IntrinsicMarksPreserved := compositeActualDerivation.b40IntrinsicMarksPreserved

theorem dualRetainsII40AndSharedIII07 :
    dualDivineVocabulary.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) ∧
    dualDivineVocabulary.AdequateIdea (Sum.inr 6) ∧
    dualConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    dualConatus.effectOfPersistence (107 : Nat) (111 : Nat) := by
  have prev : dualDivineVocabulary.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    .inl (.inl (.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩))
  have derived := dualDivineThroughII13.II40 dualRetainedDerivation (3 : Nat)
    [Sum.inr 4] (Sum.inr 6) (.inl rfl) trivial ⟨rfl,rfl,rfl⟩
    (fun p mem => (List.mem_singleton.mp mem).symm ▸ ⟨prev,compositeCommonSeedAdequate⟩)
  let F := dualThroughIIIAgency.toThroughIIIPersistence
  have own := (F.III07 (3 : Nat) (taggedFinite 3 (by decide))).1 (106 : Nat)
  have other := (F.III07 (107 : Nat) (taggedFinite 107 (by decide))).1 (111 : Nat)
  exact ⟨derived.1,derived.2,own.mp dualIII01FirstActionAndPassionWithSecondAction.2.1.1,
    other.mp dual111Follows107⟩

/-- Retain the already tested bodily evaluation and its explicitly
warranted obstruction. In particular, apprehending the same divine
content is not silently entered as a bodily evaluation. -/
def dualEvaluation : EthicaPartIV.Vocabulary dualAffect where
  usefulTo := compositeEthicalVocabulary.usefulTo
  certainlyKnowsUseful := compositeEthicalVocabulary.certainlyKnowsUseful
  blocksHaving := (compositeScopedEthicalVocabulary True True).blocksHaving
  certainlyKnowsObstruction := (compositeScopedEthicalVocabulary True True).certainlyKnowsObstruction
  byEssenceEntailsExistence := compositeEthicalVocabulary.byEssenceEntailsExistence
  byEssenceExcludesExistence := compositeEthicalVocabulary.byEssenceExcludesExistence
  knowsCausesSettleProduction := compositeEthicalVocabulary.knowsCausesSettleProduction
  pullsToward := compositeEthicalVocabulary.pullsToward
  incompatibleEnds := compositeEthicalVocabulary.incompatibleEnds
  temporalAspect := compositeEthicalVocabulary.temporalAspect
  appetiteForEnd := compositeEthicalVocabulary.appetiteForEnd
  explicableThroughOwnLaws := compositeEthicalVocabulary.explicableThroughOwnLaws
  eligibleSingular := compositeEthicalVocabulary.eligibleSingular
  powerRank := compositeEthicalVocabulary.powerRank

def dualPractical : EthicaPartIV.PracticalEssence dualEvaluation dualConatus where
  judgedGood := dualEvaluation.Good
  judgedBad := dualEvaluation.Bad
  seeksByOwnLaws h x t := dualEvaluation.Good h x ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase t x
  avoidsByOwnLaws h x _ := dualEvaluation.Bad h x
  desiresLivingWell h := dualDivineVocabulary.human h ∧ ∃ e, dualAffect.Acts h e
  desiresActualLife h := dualDivineVocabulary.human h ∧ ∃ e, dualConatus.effectOfPersistence h e
  priorInConception h e p := e ≠ p ∧ ¬ dualConatus.effectOfPersistence h p
  properUtilityBasis h e := dualEvaluation.VirtuousPower h e ∧
    ∃ p, dualConatus.effectOfPersistence h p
  reasonDirects h e := dualDivineVocabulary.human h ∧ dualAffect.Acts h e
  livedThroughOwnPower := dualAffect.Acts
  preservesThroughOwnPower := dualConatus.effectOfPersistence
  preservativeCapacity := occurrenceRank
  virtueDegree := occurrenceRank
  neglectsPreservation h := ¬ dualConatus.tendsToPersist h
  impotentInPreservation h := ¬ dualConatus.tendsToPersist h

theorem dualPracticalLaws : EthicaPartIV.PracticalBridges dualEvaluation dualConatus dualPractical where
  b20VirtueOrderPreservesCapacityOrder _ _ w := w
  b20NeglectShowsImpotence _ w := w
  b21DesiringWellExpressesActualEssence _ w := ⟨w.2.choose,w.2.choose_spec.1⟩
  b21SameEndInPersistentEffort _ e desired persists := ⟨desired.1,e,persists⟩
  b22EssenceCannotPrecedeItself _ _ h := h.1 rfl
  b22VirtueUsesThisEssence _ _ virtue := virtue.2.1
  b22PriorityWouldTransferToSameEssence _ _ _ _ persistent priority := (priority.2 persistent).elim
  b22cVirtueIsAnInstanceOfLivingWell _ e virtue := ⟨virtue.1,e,virtue.2.1,.inl virtue.2.1,virtue.2.1⟩
  b22cLivingDesireSuppliesUtilityBasis _ _ virtue desire := ⟨virtue,desire.2⟩
  b23PartialEffectNotThroughOwnLaws _ _ passive := passive.2.2
  b23AdequateAgencySatisfiesOwnLaws _ _ active := ⟨active.1,active.1⟩
  b24VirtueGivesAgency _ _ virtue := ⟨virtue.2.1,.inl virtue.2.1,virtue.2.1⟩
  b24AdequateProximateOriginIsRational _ _ virtue actual := ⟨virtue.1,actual⟩
  b24ThisAgencyCountsAsLivingAndPreservation h _ virtue := by
    have person : dualPerson h := virtue.1
    have nonzero : h ≠ (0 : Nat) := by
      rcases person with e | e
      · exact fun z => (by decide : (3 : Nat) ≠ 0) (e.symm.trans z)
      · exact fun z => (by decide : (107 : Nat) ≠ 0) (e.symm.trans z)
    exact ⟨⟨virtue.2.1,.inl virtue.2.1,virtue.2.1⟩,nonzero,virtue.2.1⟩
  b24RationalOriginSufficesForThisEffect _ _ w := w.2

def dualThroughIVAgency : EthicaClosed.ThroughIVAgency where
  toThroughIVVirtue := {
    toThroughIIIPersistence := dualThroughIIIAgency.toThroughIIIPersistence
    evaluation := dualEvaluation
    practical := dualPractical
    practicalLaws := dualPracticalLaws }
  agency := dualThroughIIIAgency.agency
  individuals := dualThroughIIIAgency.individuals
  constitution := dualThroughIIIAgency.constitution
  mentalPart := dualThroughIIIAgency.mentalPart

theorem dualIIIIVExactOriginAndUtilityBasis :
    dualEvaluation.VirtuousPower (3 : Nat) (106 : Nat) ∧
    dualPractical.properUtilityBasis (3 : Nat) (106 : Nat) ∧
    ¬ dualEvaluation.VirtuousPower (3 : Nat) (5 : Nat) ∧
    dualEvaluation.VirtuousPower (107 : Nat) (111 : Nat) ∧
    dualPractical.properUtilityBasis (107 : Nat) (111 : Nat) := by
  have a := dualIII01FirstActionAndPassionWithSecondAction
  have sa : dualDivineVocabulary.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    .inl (.inl (.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩))
  have sb := (show dualDivineVocabulary.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) from
    .inl dualOccurrenceBothMindsReceiveOwnCausalImages.2.2.1)
  have sc := (show dualDivineVocabulary.perceivesOccurrenceIdea (107 : Nat) (Sum.inl 108) from
    .inl dualOccurrenceBothMindsReceiveOwnCausalImages.2.2.2.1)
  have ok := (compositeAdequacyIffNotFragmentary (Sum.inl 108)).mpr (by simp [compositeFragmentaryInput])
  have x := (dualThroughIVAgency.IV23 (3 : Nat) (106 : Nat) (Sum.inr 4) (.inl rfl) trivial sa a.1).2
    compositeCommonSeedAdequate
  have no := (dualThroughIVAgency.IV23 (3 : Nat) (5 : Nat) (Sum.inl 8) (.inl rfl) trivial sb a.2.2.1).1
    (fun good => (compositeAdequacyIffNotFragmentary _).mp good (.inr rfl))
  have y := (dualThroughIVAgency.IV23 (107 : Nat) (111 : Nat) (Sum.inl 108) (.inr rfl) trivial sc a.2.2.2.2.1).2 ok
  exact ⟨x,(dualThroughIVAgency.V.IV24 (3 : Nat) (106 : Nat) (taggedFinite 3 (by decide)) (.inl rfl)).mp x |>.2.2.2,
    no,y,(dualThroughIVAgency.V.IV24 (107 : Nat) (111 : Nat) (taggedFinite 107 (by decide)) (.inr rfl)).mp y |>.2.2.2⟩

def dualBodilyEvaluations : dualThroughIVAgency.BodilyEvaluations where
  covered h x := dualEvaluation.Good h x ∨ dualEvaluation.Bad h x
  witnessed := by
    intro h x evaluated
    obtain ⟨b,o,p,bExt,xExt⟩ := compositeEvaluationsWithBodilyWitness.witnessed h x evaluated
    exact ⟨b,o,⟨.inl p.ownBody,p.body,p.sourceBody,.inl p.occurs,p.source⟩,bExt,xExt⟩

theorem dualIV29BothBranchEvaluationsOnTheSameAgency :
    dualEvaluation.Good (3 : Nat) (4 : Nat) ∧ dualEvaluation.Bad (3 : Nat) (108 : Nat) ∧
    ∀ h x : Nat, dualBodilyEvaluations.covered h x →
      ∃ b o a, featureConceptualEdgeBase.AttributeOf a (0 : Nat) ∧ dualDivineVocabulary.extendsAttribute a ∧
        featureConceptualEdgeBase.ofAttribute b a ∧ featureConceptualEdgeBase.ofAttribute x a ∧
        dualDivineVocabulary.directMindObject h b ∧ dualDivineVocabulary.objectOccurrence b o ∧
        featureConceptualEdgeBase.causes x (.operation b o) :=
  ⟨compositeActualOwnBodyHelpful,
    (compositeActualIV08ScopedObstruction True True).2.1.mpr ⟨trivial,trivial⟩,
    fun h x covered => dualThroughIVAgency.IV29ForCoveredEvaluations dualBodilyEvaluations
      (0 : Nat) h x (mixedGodAt (O := Bool)) covered⟩

def dualEternalAspect : EthicaPartV.EternalAspect dualDivineVocabulary where
  necessityAspectOf i b := featureConceptualEdgeBase.ideatum i = .essence b
  eternallyConceived i := ∃ b, featureConceptualEdgeBase.ideatum i = .essence b
  contributesToMindEssence i h :=
    ∃ b, dualDivineVocabulary.directMindObject h b ∧ featureConceptualEdgeBase.ideatum i = .essence b
  mentallyLastsAt h t := ∃ b, dualDivineVocabulary.directMindObject h b ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase t b
  personalMemoryAt := compositeEternalAspect.personalMemoryAt
  b22ProjectBodilyEssenceFromWhole := by
    intro g b whole hg _ _ _ _ _
    have ne := (occurrenceIdeaHasThoughtAttribute (Sum.inr b)).1
    exact ⟨Sum.inr b,rfl,.inr ⟨ne,hg.1.1⟩,rfl,⟨b,rfl⟩⟩
  b23SameDirectBodySuppliesEssentialAspect _ b _ direct tag _ := ⟨b,direct,tag⟩

def dualThroughVEternal : EthicaClosed.ThroughVEternal where
  toThroughIVVirtue := dualThroughIVAgency.V
  eternal := dualEternalAspect
  eternalEssenceInPower _ _ _ hg _ _ _ _ := hg.1.1
  humanOrigin := dualDivineThroughII13.humanOrigin
  mindOrigin := dualDivineThroughII13.constitution
  mindPart := dualDivineThroughII13.partInIntellect
  finiteIdeas := dualDivineThroughII13.finiteIdeas
  occurrence := dualDivineThroughII13.occurrences
  mindBody := dualDivineThroughII13.bodilyComposition

theorem dualV23NecessityOfEachBodilyEssenceWithoutTokenIdentity :
    featureConceptualEdgeBase.ExistsNecessarily (dualCausalIdeaMode (Sum.inr 4)) ∧
    featureConceptualEdgeBase.ExistsNecessarily (dualCausalIdeaMode (Sum.inr 112)) ∧
    dualEternalAspect.contributesToMindEssence (Sum.inr 4) (3 : Nat) ∧
    dualEternalAspect.contributesToMindEssence (Sum.inr 112) (107 : Nat) ∧
    ¬ dualEternalAspect.contributesToMindEssence (Sum.inr 4) (107 : Nat) ∧
    (Sum.inr 4 : IdeaCoordinate) ≠ Sum.inl 4 ∧
    (Sum.inr 112 : IdeaCoordinate) ≠ Sum.inl 112 := by
  have god := mixedGodAt (O := Bool)
  obtain ⟨b,i,own,tag,_,_,ess,ne⟩ := dualThroughVEternal.V23 (3 : Nat) (0 : Nat) (.inl rfl) trivial god
  obtain ⟨c,j,own',tag',_,_,ess',ne'⟩ := dualThroughVEternal.V23 (107 : Nat) (0 : Nat) (.inr rfl) trivial god
  have eb := dualII13ReturnsDifferentBodies.1 b own
  have ec := dualII13ReturnsDifferentBodies.2.1 c own'
  subst b; subst c
  have ei := essenceTag i 4 tag
  have ej := essenceTag j 112 tag'
  subst i; subst j
  refine ⟨ne,ne',ess,ess',?_,by decide,by decide⟩
  rintro ⟨b,dir,tag⟩
  have eq : (4 : Nat) = b := EthicaTarget.essence.inj tag
  exact (by decide : (4 : Nat) ≠ 112) (eq.trans (dualII13ReturnsDifferentBodies.2.1 b dir))

/-- The same two-person I--V structure realizes rational action,
both evaluative bodily branches (for the first person), and two
distinct bodily essence ideas. This is not the set of every
supplemental law in I--V. -/
theorem dualFivePartBackboneWithExactPracticalActs :
    dualPractical.properUtilityBasis (3 : Nat) (106 : Nat) ∧
    dualPractical.properUtilityBasis (107 : Nat) (111 : Nat) ∧
    dualEvaluation.Good (3 : Nat) (4 : Nat) ∧ dualEvaluation.Bad (3 : Nat) (108 : Nat) ∧
    dualEternalAspect.contributesToMindEssence (Sum.inr 4) (3 : Nat) ∧
    dualEternalAspect.contributesToMindEssence (Sum.inr 112) (107 : Nat) :=
  ⟨dualIIIIVExactOriginAndUtilityBasis.2.1,dualIIIIVExactOriginAndUtilityBasis.2.2.2.2,
    dualIV29BothBranchEvaluationsOnTheSameAgency.1,dualIV29BothBranchEvaluationsOnTheSameAgency.2.1,
    dualV23NecessityOfEachBodilyEssenceWithoutTokenIdentity.2.2.1,
    dualV23NecessityOfEachBodilyEssenceWithoutTokenIdentity.2.2.2.1⟩

/-- Transport the old exact self/body aspect route, not a claim
that every human has already formed this particular cognition. -/
def dualAspectKnowledge : EthicaPartV.AspectKnowledge dualEternalAspect where
  understandsThingUnderEternity := compositeUnderEternity
  throughBodilyDuration := compositeAspectKnowledge.throughBodilyDuration
  throughBodilyEssence := compositeUnderEternity
  knowsGodThrough := compositeRecognizesDependence
  knowsInGodAndThrough := compositeRecognizesDependence
  b29TemporalGroundAloneCannotExplainThisNecessity := compositeAspectKnowledge.b29TemporalGroundAloneCannotExplainThisNecessity
  b29ExhaustiveConstitutiveRoutes _ _ _ _ _ sees _ _ _ _ := .inr sees
  b30RecognizingDivineDependenceInSameIdea _ b _ _ _ _ _ body _ inh cH cB :=
    ⟨⟨inh,cH,b,body,cB⟩,⟨inh,cH,b,body,cB⟩⟩

def dualThroughVEternalKnowledge : EthicaClosed.ThroughVEternalKnowledge where
  toThroughVEternal := dualThroughVEternal
  aspectKnowledge := dualAspectKnowledge
  derivation := dualRetainedDerivation

theorem dualV31ExactSeedOnSharedFivePartStructure :
    dualEternalAspect.contributesToMindEssence (Sum.inr 4) (3 : Nat) ∧
    featureConceptualEdgeBase.ExistsNecessarily (dualCausalIdeaMode (Sum.inr 4)) ∧
    dualAspectKnowledge.knowsGodThrough (3 : Nat) (0 : Nat) (Sum.inr 4) ∧
    dualAspectKnowledge.throughBodilyEssence (3 : Nat) (4 : Nat) (Sum.inr 4) ∧
    dualRetainedDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
    dualDivineVocabulary.AdequateIdea (Sum.inr 6) ∧
    dualAffect.Acts (3 : Nat) (dualCausalIdeaMode (Sum.inr 6)) ∧
    dualPractical.properUtilityBasis (3 : Nat) (dualCausalIdeaMode (Sum.inr 6)) := by
  have see : dualDivineVocabulary.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    .inl (.inl (.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩))
  have step : dualRetainedDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) :=
    compositeActualII40AndIII01Scope.1
  obtain ⟨g,hg,known,seed,_,adequate⟩ := dualThroughVEternalKnowledge.V31AdequateDerivation
    (3 : Nat) (4 : Nat) (Sum.inr 4) (Sum.inr 3) (Sum.inr 6) [Sum.inr 4] (.inl rfl)
    trivial (.inl ⟨rfl,rfl⟩) ⟨rfl,.inl rfl,rfl⟩ ⟨rfl,.inr rfl,rfl⟩ step (by simp)
    (fun i mem => (List.mem_singleton.mp mem).symm ▸ ⟨see,compositeCommonSeedAdequate⟩)
  have gzero : g = (0 : Nat) := hg.1.1
  subst g
  exact ⟨dualV23NecessityOfEachBodilyEssenceWithoutTokenIdentity.2.2.1,
    dualV23NecessityOfEachBodilyEssenceWithoutTokenIdentity.1,known,seed,step,adequate,
    dualIII01FirstActionAndPassionWithSecondAction.2.1,dualIIIIVExactOriginAndUtilityBasis.2.1⟩

/-- Essential constitution is not possession of that essence idea
as an actual premise. This is an obstruction in the current
perception relation, not a restriction on the person's nature. -/
theorem dualV23DoesNotAlreadyGiveSecondPersonsIntuitiveSeed :
    dualEternalAspect.contributesToMindEssence (Sum.inr 112) (107 : Nat) ∧
    featureConceptualEdgeBase.ExistsNecessarily (dualCausalIdeaMode (Sum.inr 112)) ∧
    ¬ dualDivineVocabulary.perceivesOccurrenceIdea (107 : Nat) (Sum.inr 112) := by
  refine ⟨dualV23NecessityOfEachBodilyEssenceWithoutTokenIdentity.2.2.2.1,
    dualV23NecessityOfEachBodilyEssenceWithoutTokenIdentity.2.1,?_⟩
  rintro (((base | reflex) | identified) | shared)
  · exact (by decide : (107 : Nat) ≠ 3) base.2
  · exact (by decide : (107 : Nat) ≠ 3) reflex.2
  · exact Sum.noConfusion identified.2
  · rcases shared.2 with eq | eq
    · exact Sum.noConfusion eq
    · exact (by decide : (112 : Nat) ≠ 0) (Sum.inr.inj eq)

def dualFiniteIntuition (h : Nat) (q : IdeaCoordinate) : Prop :=
  dualRetainedDerivation.followsInMind [Sum.inr 4] q h ∧ dualAffect.Acts h (dualCausalIdeaMode q)

def dualEternalSelf (g : Nat) (i : IdeaCoordinate) : Prop :=
  dualDivineVocabulary.comprehensiveIdeaOf i g ∧
  featureConceptualEdgeBase.ExistsNecessarily (dualCausalIdeaMode i) ∧
  featureConceptualEdgeBase.InGod g (dualCausalIdeaMode i)

def dualIntellectualLove : EthicaPartV.IntellectualLove dualDivineVocabulary where
  mindIsFormalCauseQuaEternal := dualFiniteIntuition
  contemplatesSelf h q := dualFiniteIntuition h q ∨ dualEternalSelf h q
  fulfillmentByUnderstanding h q :=
    (dualFiniteIntuition h q ∧ featureIntellectualGain q) ∨ dualEternalSelf h q
  seesCauseAsEternal (h g : Nat) q :=
    (g = 0 ∧ dualFiniteIntuition h q) ∨ (g = h ∧ dualEternalSelf g q)
  notSolelyImaginedAsPresent h q :=
    (dualFiniteIntuition h q ∨ dualEternalSelf h q) ∧ q ≠ (Sum.inl 8 : IdeaCoordinate)
  hasEternalGround := compositeLoveVocabulary.hasEternalGround
  eternalLoveAspect := compositeLoveVocabulary.eternalLoveAspect
  finitePassiveLove h q := dualAffect.Suffers h (dualCausalIdeaMode q)
  infinitePerfection := featureConceptualEdgeBase.God
  intellectualInfinity := compositeLoveVocabulary.intellectualInfinity
  representsRestrictedActivity h g q j :=
    dualEternalSelf g j ∧ dualFiniteIntuition h q ∧ dualDivineVocabulary.objectiveIncludedIn q j
  directedToHumanQua g h q :=
    ∃ j, dualEternalSelf g j ∧ dualFiniteIntuition h q ∧ dualDivineVocabulary.objectiveIncludedIn q j

theorem dualV36SameActAndVirtueWithDistinctLoveTokens :
    EthicaPartV.IntellectuallyLoves dualIntellectualLove (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    EthicaPartV.IntellectuallyLoves dualIntellectualLove (0 : Nat) (0 : Nat) (Sum.inl 0) ∧
    dualIntellectualLove.representsRestrictedActivity (3 : Nat) (0 : Nat) (Sum.inr 6) (Sum.inl 0) ∧
    dualPractical.properUtilityBasis (3 : Nat) (106 : Nat) ∧
    (Sum.inr 6 : IdeaCoordinate) ≠ Sum.inl 0 := by
  have actual := dualV31ExactSeedOnSharedFivePartStructure.2.2.2.2
  have finite : dualFiniteIntuition 3 (Sum.inr 6) := ⟨actual.1,actual.2.2.1⟩
  have love : EthicaPartV.IntellectuallyLoves dualIntellectualLove (3 : Nat) (0 : Nat) (Sum.inr 6) :=
    ⟨.inl ⟨finite,by unfold featureIntellectualGain; decide⟩,.inl ⟨rfl,finite⟩,.inl finite,fun eq => Sum.noConfusion eq⟩
  obtain ⟨j,whole,isRoot,part⟩ := EthicaPartV.Extended.V36 featureExtendedI
    dualDivineThroughII13.II dualIntellectualLove (3 : Nat) (0 : Nat) (Sum.inr 6)
    (mixedGodAt (O := Bool)) trivial (by change (3 : Nat) ≠ 0; decide) love
    id
    (fun j comp necessary inGod _ =>
      ⟨.inr ⟨comp,necessary,inGod⟩,.inr ⟨rfl,comp,necessary,inGod⟩⟩)
    (by
      intro j _ self
      rcases self with fin | div
      · exact (by decide : (0 : Nat) ≠ 3) fin.1.2.2 |>.elim
      · exact ⟨.inr div,⟨.inr div,fun wrong => (by decide : (0 : Nat) ≠ 8)
          (Sum.inl.inj (div.1.1.symm.trans wrong))⟩,div.1.1⟩)
    (by
      intro _
      obtain ⟨g,hg,_,places,_⟩ := EthicaPartI.Extended.I15 featureExtendedI
      have eq : g = (0 : Nat) := hg.1.1
      subst g
      exact places (3 : Nat) trivial)
    (by
      intro j _ _ _ _ infinite
      have eq : j = (Sum.inl 0 : IdeaCoordinate) := infinite
      subst j
      obtain ⟨root,full,nec,locus⟩ := dualDivineThroughII13.toThroughII.II03 (0 : Nat) (mixedGodAt (O := Bool))
      have id : root = (Sum.inl 0 : IdeaCoordinate) := full.1
      subst root
      exact ⟨⟨full,nec,(locus (0 : Nat)).mpr rfl⟩,finite,⟨⟨(6 : Nat),rfl⟩,rfl⟩⟩)
  have eq : j = (Sum.inl 0 : IdeaCoordinate) := isRoot
  subst j
  exact ⟨love,whole,part,actual.2.2.2,by decide⟩

/-- This register retains the original finite joy/sadness records
and can register the second person's actual bodily capacity change
without classifying that change as joy or as a passion of God. -/
def dualRegisteredTransition (h : Nat) : Prop :=
  (∃ x : Nat, ∃ t : Bool,
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution h x t .joy ∨
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution h x t .sadness) ∨
  (dualDivineVocabulary.human h ∧
    ∃ b : Nat, dualDivineVocabulary.directMindObject h b ∧
      dualAffect.capacityAt b false < dualAffect.capacityAt b true)

theorem dualWholeCauseOfDivineContributions (g e : Nat) (hg : featureConceptualEdgeBase.God g)
    (c : dualAffect.causallyContributes g e) : dualAffect.clearFromCauseAlone g e :=
  compositeDivineCausalSubjectScope.contributesOnlyAsEntireCause g e hg c

theorem dualV17DivineImpassivityOnTheSameActAndLoveModel :
    (∀ e : Nat, ¬ dualAffect.Suffers (0 : Nat) e) ∧ ¬ dualRegisteredTransition 0 ∧
    dualRegisteredTransition 107 ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inl 8) ∧
    ¬ dualDivineVocabulary.AdequateIdea (Sum.inl 8) ∧
    dualAffect.Suffers (3 : Nat) (5 : Nat) ∧
    EthicaPartV.IntellectuallyLoves dualIntellectualLove (3 : Nat) (0 : Nat) (Sum.inr 6) := by
  have scope := EthicaClosed.V17ForRegisteredTransitions featureExtendedI dualAffect dualRegisteredTransition
    dualWholeCauseOfDivineContributions
    (by
      intro g god recorded
      rcases recorded with ⟨e,t,finite⟩ | ⟨person,_,_,_⟩
      · exact compositeDivineCausalSubjectScope.transitionRequiresChangeInDivineExpression
          g e t god finite
      · have eq : (g : Nat) = (0 : Nat) := god.1.1
        subst g
        rcases person with h | h
        · exact ((by decide : (0 : Nat) ≠ 3) h).elim
        · exact ((by decide : (0 : Nat) ≠ 107) h).elim)
    (0 : Nat) (mixedGodAt (O := Bool))
  have reg : dualRegisteredTransition 107 :=
    .inr ⟨.inr rfl,(112 : Nat),.inr ⟨rfl,rfl⟩,by decide⟩
  exact ⟨scope.1,scope.2,reg,compositeV17TruthOfPerceptNotAdequacy.2.1,
    compositeV17TruthOfPerceptNotAdequacy.2.2.1,dualIII01FirstActionAndPassionWithSecondAction.2.2.2.1,
    dualV36SameActAndVirtueWithDistinctLoveTokens.1⟩

/-- On this carrier there is one nondivine constitutive source for
body112, not two. A second idea token alone cannot furnish another
constitutive part in II.15's causal reading. -/
theorem dualII15Body112HasUniqueFiniteConstitutiveSource (p : Nat) (nz : p ≠ 0)
    (causal : featureConceptualEdgeBase.causes p (.existence (112 : Nat))) : p = 116 := by
  change ((p = 0 ∨ (3 ≤ 112 ∧ p = 116)) ∨ False) ∨
    (112 = 4 ∧ (p = 112 ∨ p = 116)) at causal
  rcases causal with ((zero | e) | no) | extra
  · exact (nz zero).elim
  · exact e.2
  · exact no.elim
  · omega

theorem dualII15TwoFiniteConstitutivePartsBlocked :
    ¬ AtLeast Nat 2 (fun p => p ≠ 0 ∧ featureConceptualEdgeBase.causes p (.existence (112 : Nat))) := by
  rintro ⟨f,sources,unique⟩
  have p := sources (0 : Fin 2)
  have q := sources (1 : Fin 2)
  have same := (dualII15Body112HasUniqueFiniteConstitutiveSource _ p.1 p.2).trans
    (dualII15Body112HasUniqueFiniteConstitutiveSource _ q.1 q.2).symm
  exact (by decide : (0 : Fin 2) ≠ 1) (unique _ _ same)

def dualPartRegistration (p b : Nat) : Prop :=
  compositeParts.bodyPartOf p b ∨ (b = 112 ∧ (p = 116 ∨ p = 120))

def dualStructuralComposition : dualDivineThroughII13.StructuralComposition where
  partOf := dualPartRegistration
  ideaPartOf i j :=
    ∃ p b, dualPartRegistration p b ∧
      featureConceptualEdgeBase.ideatum i = .existence p ∧
      featureConceptualEdgeBase.ideatum j = .existence b ∧
      ∃ e root, featureConceptualEdgeBase.ideatum e = .essence p ∧
        dualDivineVocabulary.objectiveIncludedIn e root ∧
        dualDivineVocabulary.ideaRepresentsTemporalExistence e p
  describeActualPart := by
    intro g p b god part
    have ne : p ≠ b := by
      intro eq
      rcases part with ⟨hb,whereP⟩ | ⟨hb,whereP⟩
      · have h : (p : Nat) = (4 : Nat) := eq.trans hb
        rcases whereP with hp | hp | hp
        · exact (by decide : (4 : Nat) ≠ 108) (h.symm.trans hp)
        · exact (by decide : (4 : Nat) ≠ 112) (h.symm.trans hp)
        · exact (by decide : (4 : Nat) ≠ 116) (h.symm.trans hp)
      · have h : (p : Nat) = (112 : Nat) := eq.trans hb
        rcases whereP with hp | hp
        · exact (by decide : (112 : Nat) ≠ 116) (h.symm.trans hp)
        · exact (by decide : (112 : Nat) ≠ 120) (h.symm.trans hp)
    have dur : dualDivineVocabulary.Duration p (false : Bool) (false : Bool) :=
      ⟨⟨.inl rfl,fun t _ ht => .inl (.inr (ht.elim id (fun impossible => Bool.noConfusion impossible)))⟩,id⟩
    exact ⟨ne,trivial,⟨false,false,dur⟩,⟨(1 : Nat),god.1.1,rfl⟩,Sum.inr p,Sum.inl p,rfl,rfl⟩
  rootTag := by
    intro g root full
    have h : root = (Sum.inl 0 : IdeaCoordinate) := full.1
    subst root
    exact congrArg EthicaTarget.existence full.2.symm
  preserveComposition _ b p _ root e _ _ part _ bj ep ip included tempor :=
    ⟨p,b,part,ip,bj,e,root,ep,included,tempor⟩

theorem dualStructuralContainment : ContainmentBridges dualDivineVocabulary :=
  ⟨featureJointContainment.b08FormalEssenceContainmentMatchesEssentialProduction,
    featureJointContainment.b08ObjectiveContainmentMatchesLinkedIdeas,
    featureJointContainment.b08DurationRequiresFurtherRepresentationalContent⟩

def dualTwoRegisteredParts (i : Fin 2) : Nat := if i.val = 0 then 116 else 120

private theorem dualTwoRegisteredPartsInj (i j : Fin 2) (eq : dualTwoRegisteredParts i = dualTwoRegisteredParts j) : i = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  unfold dualTwoRegisteredParts at eq
  by_cases z : i.val = 0 <;> by_cases w : j.val = 0 <;> simp_all <;> omega

theorem dualII15TwoRegisteredPartsWithoutAddedDirectCauses :
    AtLeast IdeaCoordinate 2 (dualStructuralComposition.ideaPartOf · (Sum.inl 112)) ∧
    ¬ featureConceptualEdgeBase.causes (120 : Nat) (.existence (112 : Nat)) := by
  have members : AtLeast Nat 2 (dualPartRegistration · 112) :=
    ⟨dualTwoRegisteredParts,by
      intro i
      apply Or.inr
      refine ⟨rfl,?_⟩
      unfold dualTwoRegisteredParts
      split <;> simp,dualTwoRegisteredPartsInj⟩
  obtain ⟨j,_,tag,ideas⟩ := dualDivineThroughII13.II15FromRegisteredConstitution
    dualStructuralContainment dualStructuralComposition (107 : Nat) (112 : Nat) (0 : Nat) 2
    (.inr rfl) trivial (mixedGodAt (O := Bool)) (.inr ⟨rfl,rfl⟩) members
  have exactJ := existenceTag j 112 tag
  subst j
  exact ⟨ideas,fun cause => (by decide : (120 : Nat) ≠ 116)
    (dualII15Body112HasUniqueFiniteConstitutiveSource 120 (by decide) cause)⟩

theorem dualIII03SecondActualOriginWithIndependentComposition :
    AtLeast IdeaCoordinate 2 (dualStructuralComposition.ideaPartOf · (Sum.inl 112)) ∧
    dualAffect.Acts (107 : Nat) (111 : Nat) ∧
    ∃ i, dualDivineVocabulary.perceivesOccurrenceIdea (107 : Nat) i ∧
      dualScopedAgency.causedThroughIdea (107 : Nat) i (111 : Nat) ∧
      dualDivineVocabulary.AdequateIdea i := by
  have a := dualIII01FirstActionAndPassionWithSecondAction.2.2.2.2.1
  have seen : dualDivineVocabulary.perceivesOccurrenceIdea (107 : Nat) (Sum.inl 108) :=
    .inl dualOccurrenceBothMindsReceiveOwnCausalImages.2.2.2.1
  have active := dualIII01FirstActionAndPassionWithSecondAction.2.2.2.2.2.1
  exact ⟨dualII15TwoRegisteredPartsWithoutAddedDirectCauses.1,active,
    (dualThroughIIIAgency.III03Located (107 : Nat) (111 : Nat) (.inr rfl) trivial
      ⟨Sum.inl 108,seen,a⟩).1 active⟩

/-- A narrowly specified extra act of knowing. An idea's essential
contribution is not an act of perception. The guard records the extra
epistemic permission without changing who owns which actual body. -/
def dualOwnEssenceAccess (enabled : Prop) (h : Nat) (i : IdeaCoordinate) : Prop :=
  enabled ∧ h = 107 ∧ ∃ b : Nat, dualDivineVocabulary.directMindObject h b ∧
    featureConceptualEdgeBase.ideatum i = .essence b

def dualEssenceVocabulary (enabled : Prop) : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { dualDivineVocabulary with
    perceivesOccurrenceIdea (h : Nat) i := dualDivineVocabulary.perceivesOccurrenceIdea h i ∨ dualOwnEssenceAccess enabled h i
    divineIdeaQuaMind i (h : Nat) := dualDivineVocabulary.divineIdeaQuaMind i h ∨ dualOwnEssenceAccess enabled h i }

private theorem dualEssenceAccessHasExactTag {enabled : Prop} {h : Nat} {i : IdeaCoordinate}
    (access : dualOwnEssenceAccess enabled h i) :
    h = 107 ∧ i = (Sum.inr 112 : IdeaCoordinate) := by
  obtain ⟨_,rfl,b,own,tag⟩ := access
  have same := dualII13ReturnsDifferentBodies.2.1 b own
  subst b
  exact ⟨rfl,essenceTag i 112 tag⟩

private theorem dualEssenceAccessNoBodilyReplacement {enabled : Prop} {h b : Nat} {i : IdeaCoordinate} {o : Bool}
    (rep : dualDivineVocabulary.occurrenceRepresentedBy i b o) :
    ¬ dualOwnEssenceAccess enabled h i := by
  intro own
  have tag := (dualEssenceAccessHasExactTag own).2
  rcases rep with old | new
  · exact Sum.noConfusion (old.1.symm.trans tag)
  · exact Sum.noConfusion (new.1.symm.trans tag)

theorem dualEssencePerceptionNoninterference (enabled : Prop) (h b : Nat) (i : IdeaCoordinate) (o : Bool)
    (rep : dualDivineVocabulary.occurrenceRepresentedBy i b o) :
    (dualEssenceVocabulary enabled).perceivesOccurrenceIdea h i ↔
      dualDivineVocabulary.perceivesOccurrenceIdea h i :=
  ⟨fun a => a.resolve_right (dualEssenceAccessNoBodilyReplacement rep),Or.inl⟩

theorem dualOwnEssenceAccessIffGuard (enabled : Prop) :
    (dualEssenceVocabulary enabled).perceivesOccurrenceIdea (107 : Nat) (Sum.inr 112) ↔ enabled := by
  refine ⟨fun now => (now.resolve_left dualV23DoesNotAlreadyGiveSecondPersonsIntuitiveSeed.2.2).1,?_⟩
  exact fun yes => .inr ⟨yes,rfl,(112 : Nat),.inr ⟨rfl,rfl⟩,rfl⟩

theorem dualEssenceMindPart (enabled : Prop) : MindPartBridges (dualEssenceVocabulary enabled) where
  b11cPrimaryFiniteIdeaMakesMindPart := dualDivineMindPart.b11cPrimaryFiniteIdeaMakesMindPart
  b11cQuaMindSupportsPerception _ _ _ := Iff.rfl
  b12SameObjectPredecessorFixesMindQualification h x o i j p pr tag rep conn prev edge :=
    .inl (dualDivineMindPart.b12SameObjectPredecessorFixesMindQualification h x o i j p pr tag rep conn prev edge)

theorem dualEssenceMindBody (enabled : Prop) : MindBodyBridges (dualEssenceVocabulary enabled) := by
  refine { dualDivineMindBodyBridges with
    b13SensedBodySample := ?_
    b13DifferentPrimaryObjectExcludesQuaMind := ?_
    b13DistinctObjectHasPerceptuallyDisallowedEffect := ?_ }
  · intro h hh real
    obtain ⟨b,a,j,o,body,finite,sensed,tag,occ,see⟩ := dualDivineMindBodyBridges.b13SensedBodySample h hh real
    exact ⟨b,a,j,o,body,finite,sensed,tag,occ,fun i rep => .inl (see i rep)⟩
  · intro h x b o i j primary tag ne rep qua
    exact dualDivineMindBodyBridges.b13DifferentPrimaryObjectExcludesQuaMind h x b o i j primary tag ne rep
      (qua.resolve_right (dualEssenceAccessNoBodilyReplacement rep))
  · intro h b x y hh body db dx distinct effect
    obtain ⟨o,occ,finite,see,notBody,notThought⟩ :=
      dualDivineMindBodyBridges.b13DistinctObjectHasPerceptuallyDisallowedEffect h b x y hh body db dx distinct effect
    exact ⟨o,occ,finite,fun i rep now => see i rep ((dualEssencePerceptionNoninterference enabled h x i o rep).mp now),
      notBody,notThought⟩

def dualEssenceThroughII13 (enabled : Prop) : EthicaClosed.ThroughIIConstitution where
  toThroughII := { dualThroughII13.toThroughII with
    II := ⟨⟨(dualEssenceVocabulary enabled),⟨dualDivineCore.d2,dualDivineCore.d3,dualDivineCore.d5,dualDivineCore.d6,dualDivineCore.a1,dualDivineCore.a2,dualDivineCore.a3,dualDivineCore.a4,dualDivineCore.a5⟩⟩,⟨dualCausalInitialBridges.b01ThinkingHasAModalWitness,
      dualCausalInitialBridges.b01DifferentThoughtsShareAttribute,
      dualCausalInitialBridges.b02SensedBodyHasAModalWitness,
      dualCausalInitialBridges.b02DifferentExtendedModesShareAttribute,
      dualCausalInitialBridges.b03ThoughtAndNatureConsequencesYieldComprehensiveCandidate,
      dualCausalInitialBridges.b04ComprehensiveIdeaInActualIntellect,
      dualCausalInitialBridges.b04ComprehensiveScopeIsFixed,
      dualCausalInitialBridges.b04SameComprehensiveContentSeparatesIdeaTokens,
      dualCausalInitialBridges.b05ActualFormalIdeaIsAParticularThought,
      dualCausalInitialBridges.b06AssignedAttributeCorrespondsToConcept,
      dualCausalInitialBridges.b06SelfConceivedAttributeExcludesOtherAttributeFromMode,
      dualCausalInitialBridges.b06AttributedModeHasFormalCauseQuaAttribute,
      dualCausalInitialBridges.b06AttributedCauseControlsAttributeOfConcept,
      dualCausalInitialBridges.b07AlignedKnowledgeYieldsIdeaOrder,
      dualCausalInitialBridges.b07IdeaOrderReflectsCausation⟩⟩
    explanation := EthicaClosed.FormalExplanationLaws.attributeReading (dualEssenceVocabulary enabled) }
  humanOrigin := ⟨dualCausalHumanOrigin.b10SubstantialNecessitySurvivesIntrinsicRestriction,
      dualCausalHumanOrigin.b10cActualHumanHasEssenceRepresentative⟩
  constitution := ⟨dualCausalConstitution.b11PriorIdeasConstituteActualMind,
      dualCausalConstitution.b11ActualPrimaryIdeaHasExistenceIdeatum,
      dualCausalConstitution.b11NonsingularActualObjectNeedsAttributeRoute,
      dualCausalConstitution.b11PrimaryStableInfiniteObjectSupportsIntrinsicHumanExistence⟩
  partInIntellect := dualEssenceMindPart enabled
  finiteIdeas := ⟨dualCausalFiniteIdeaBridges.b09ActualSingularIdeaHasFiniteFormalMode,
      dualCausalFiniteIdeaBridges.b09PriorFiniteThoughtStateHasIdeaBearer⟩
  occurrences := ⟨dualCausalOccurrenceBridges.b09cComprehensiveIdeaCoversFormallyOperatingOccurrence,
      dualCausalOccurrenceBridges.b09cOccurrenceHasCausalTarget,
      dualCausalOccurrenceBridges.b09cCausalEdgeAndFormalPredecessorAlign⟩
  bodilyComposition := dualEssenceMindBody enabled

def dualEssenceAffect (enabled : Prop) : EthicaPartIII.Vocabulary (dualEssenceVocabulary enabled) where
  causallyContributes := compositeAffect.causallyContributes
  clearFromCauseAlone := compositeAffect.clearFromCauseAlone
  effectIn := compositeAffect.effectIn
  isBodilyModificationOf (e b : Nat) := compositeAffect.isBodilyModificationOf e b ∨
    (e = 108 ∧ b = 112)
  ideaOfModification := compositeAffect.ideaOfModification
  capacityAt := compositeAffect.capacityAt
  supportsExercise := compositeAffect.supportsExercise
  impedesExercise := compositeAffect.impedesExercise
  bodilyChangeBetween := compositeAffect.bodilyChangeBetween
  preservesTrace := compositeAffect.preservesTrace
  preservesImage := compositeAffect.preservesImage

def dualEssenceConatus (enabled : Prop) : EthicaPartIII.ConatusVocabulary (dualEssenceAffect enabled) where
  remainsWithin := compositeConatus.remainsWithin
  destroys := compositeConatus.destroys
  definitionAffirmsNature := compositeConatus.definitionAffirmsNature
  cooccursInBearer := compositeConatus.cooccursInBearer
  opposes := compositeConatus.opposes
  tendsToPersist := compositeConatus.tendsToPersist
  effectOfActualEssence := compositeConatus.effectOfActualEssence
  effectOfPersistence := compositeConatus.effectOfPersistence

theorem dualEssenceConatusLaws (enabled : Prop) : (dualEssenceConatus enabled).ConatusBridges :=
  ⟨compositeConatusLaws.b04DefinitionAffirms, compositeConatusLaws.b04AffirmationPrecludesInternalDestruction,
    compositeConatusLaws.b05CooccurringDestroyerWouldDestroyFromWithin, compositeConatusLaws.b06RepelsWhatWouldDestroy,
    compositeConatusLaws.b06PowerInOppositionManifestsPersistence,
    compositeConatusLaws.b07ActualEssenceIdentifiesEffectsOfThisNature,
    compositeConatusLaws.b07PowerWithThisDeterminateNatureHasSameEffect⟩

def dualEssencePersistence (enabled : Prop) : EthicaPartIII.PersistenceBridges (dualEssenceConatus enabled) where
  intrinsicTerminationAt := compositePersistenceLaws.intrinsicTerminationAt
  destructionByTime := compositePersistenceLaws.destructionByTime
  b08FixedIntrinsicEndRequiresInternalDestroyer := compositePersistenceLaws.b08FixedIntrinsicEndRequiresInternalDestroyer
  b08AbsentLaterNeedsDestruction := compositePersistenceLaws.b08AbsentLaterNeedsDestruction


def dualEssenceAgency (enabled : Prop) : EthicaClosed.ScopedAgencyLaws (dualEssenceAffect enabled) where
  mentalRealization := dualScopedAgency.mentalRealization
  adequateScope := dualScopedAgency.adequateScope
  widenedScope := dualScopedAgency.widenedScope
  perceptIsActual _ _ _ := trivial
  realizeFormalEffect := by
    intro h i f qua formal
    rcases qua with old | extra
    · exact dualScopedAgency.realizeFormalEffect h i f old formal
    · obtain ⟨rfl,rfl⟩ := dualEssenceAccessHasExactTag extra
      exact ⟨(111 : Nat),.inr ⟨rfl,formal,by simp [compositeFragmentaryInput],rfl⟩⟩
  sufficientScope _ i _ adequate := (compositeAdequacyIffNotFragmentary i).mp adequate
  insufficientScope _ i _ bad := Classical.byContradiction
    (fun intact => bad ((compositeAdequacyIffNotFragmentary i).mpr intact))
  adequateRealization := dualScopedAgency.adequateRealization
  partialRealization := dualScopedAgency.partialRealization

def dualEssenceThroughIII (enabled : Prop) : EthicaClosed.ThroughIIIAgency where
  toThroughIIIPersistence := {
    toThroughII := (dualEssenceThroughII13 enabled).toThroughII
    affect := dualEssenceAffect enabled
    conatus := dualEssenceConatus enabled
    conatusLaws := dualEssenceConatusLaws enabled
    duration := dualEssencePersistence enabled }
  agency := dualEssenceAgency enabled
  individuals := (dualEssenceThroughII13 enabled).humanOrigin
  constitution := (dualEssenceThroughII13 enabled).constitution
  mentalPart := (dualEssenceThroughII13 enabled).partInIntellect

theorem dualGuardedOwnEssenceWithSameActualOperation (enabled : Prop) (allowed : enabled) :
    (dualEssenceVocabulary enabled).directMindObject (107 : Nat) (112 : Nat) ∧
    ((dualEssenceVocabulary enabled).perceivesOccurrenceIdea (107 : Nat) (Sum.inl 108)) ∧
    (dualEssenceAgency enabled).causedThroughIdea (107 : Nat) (Sum.inr 112) (111 : Nat) ∧
    (dualEssenceAffect enabled).Acts (107 : Nat) (111 : Nat) ∧
    (dualEssenceAffect enabled).Suffers (3 : Nat) (5 : Nat) := by
  obtain ⟨b,_,_,_,_,_,own,same,_⟩ := (dualEssenceThroughII13 enabled).II13 (107 : Nat) (0 : Nat)
    (.inr rfl) trivial (mixedGodAt (O := Bool))
  have see := (dualOwnEssenceAccessIffGuard enabled).mpr allowed
  obtain ⟨⟨e,origin⟩,laws⟩ := (dualEssenceThroughIII enabled).III01 (107 : Nat) (Sum.inr 112)
    (.inr rfl) trivial see
  have eq : e = (111 : Nat) := by
    obtain ⟨_,_,real⟩ := origin
    rcases real with ⟨wrong,_,_⟩ | ⟨_,_,_,correct⟩
    · exact ((by decide : (107 : Nat) ≠ 3) wrong).elim
    · exact correct
  subst e
  have ok := (compositeAdequacyIffNotFragmentary (Sum.inr 112)).mpr (by simp [compositeFragmentaryInput])
  have bIs112 := same (112 : Nat) (.inr ⟨rfl,rfl⟩)
  exact ⟨bIs112.symm ▸ own,.inl (.inl dualOccurrenceBothMindsReceiveOwnCausalImages.2.2.2.1),
    origin,(laws _ origin).1 ok,dualIII01FirstActionAndPassionWithSecondAction.2.2.2.1⟩

def dualGuardedEvaluation (enabled : Prop) : EthicaPartIV.Vocabulary (dualEssenceAffect enabled) where
  usefulTo := compositeEthicalVocabulary.usefulTo
  certainlyKnowsUseful := compositeEthicalVocabulary.certainlyKnowsUseful
  blocksHaving := (compositeScopedEthicalVocabulary True True).blocksHaving
  certainlyKnowsObstruction := (compositeScopedEthicalVocabulary True True).certainlyKnowsObstruction
  byEssenceEntailsExistence := compositeEthicalVocabulary.byEssenceEntailsExistence
  byEssenceExcludesExistence := compositeEthicalVocabulary.byEssenceExcludesExistence
  knowsCausesSettleProduction := compositeEthicalVocabulary.knowsCausesSettleProduction
  pullsToward := compositeEthicalVocabulary.pullsToward
  incompatibleEnds := compositeEthicalVocabulary.incompatibleEnds
  temporalAspect := compositeEthicalVocabulary.temporalAspect
  appetiteForEnd := compositeEthicalVocabulary.appetiteForEnd
  explicableThroughOwnLaws := compositeEthicalVocabulary.explicableThroughOwnLaws
  eligibleSingular := compositeEthicalVocabulary.eligibleSingular
  powerRank := compositeEthicalVocabulary.powerRank

def dualGuardedPractical (enabled : Prop) : EthicaPartIV.PracticalEssence (dualGuardedEvaluation enabled) (dualEssenceConatus enabled) where
  judgedGood := (dualGuardedEvaluation enabled).Good
  judgedBad := (dualGuardedEvaluation enabled).Bad
  seeksByOwnLaws h x t := (dualGuardedEvaluation enabled).Good h x ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase t x
  avoidsByOwnLaws h x _ := (dualGuardedEvaluation enabled).Bad h x
  desiresLivingWell h := (dualEssenceVocabulary enabled).human h ∧ ∃ e, (dualEssenceAffect enabled).Acts h e
  desiresActualLife h := (dualEssenceVocabulary enabled).human h ∧ ∃ e, (dualEssenceConatus enabled).effectOfPersistence h e
  priorInConception h e p := e ≠ p ∧ ¬ (dualEssenceConatus enabled).effectOfPersistence h p
  properUtilityBasis h e := (dualGuardedEvaluation enabled).VirtuousPower h e ∧
    ∃ p, (dualEssenceConatus enabled).effectOfPersistence h p
  reasonDirects h e := (dualEssenceVocabulary enabled).human h ∧ (dualEssenceAffect enabled).Acts h e
  livedThroughOwnPower := (dualEssenceAffect enabled).Acts
  preservesThroughOwnPower := (dualEssenceConatus enabled).effectOfPersistence
  preservativeCapacity := occurrenceRank
  virtueDegree := occurrenceRank
  neglectsPreservation h := ¬ (dualEssenceConatus enabled).tendsToPersist h
  impotentInPreservation h := ¬ (dualEssenceConatus enabled).tendsToPersist h

theorem dualGuardedPracticalLaws (enabled : Prop) : EthicaPartIV.PracticalBridges (dualGuardedEvaluation enabled) (dualEssenceConatus enabled) (dualGuardedPractical enabled) where
  b20VirtueOrderPreservesCapacityOrder _ _ w := w
  b20NeglectShowsImpotence _ w := w
  b21DesiringWellExpressesActualEssence _ w := ⟨w.2.choose,w.2.choose_spec.1⟩
  b21SameEndInPersistentEffort _ e desired persists := ⟨desired.1,e,persists⟩
  b22EssenceCannotPrecedeItself _ _ h := h.1 rfl
  b22VirtueUsesThisEssence _ _ virtue := virtue.2.1
  b22PriorityWouldTransferToSameEssence _ _ _ _ persistent priority := (priority.2 persistent).elim
  b22cVirtueIsAnInstanceOfLivingWell _ e virtue := ⟨virtue.1,e,virtue.2.1,.inl virtue.2.1,virtue.2.1⟩
  b22cLivingDesireSuppliesUtilityBasis _ _ virtue desire := ⟨virtue,desire.2⟩
  b23PartialEffectNotThroughOwnLaws _ _ passive := passive.2.2
  b23AdequateAgencySatisfiesOwnLaws _ _ active := ⟨active.1,active.1⟩
  b24VirtueGivesAgency _ _ virtue := ⟨virtue.2.1,.inl virtue.2.1,virtue.2.1⟩
  b24AdequateProximateOriginIsRational _ _ virtue actual := ⟨virtue.1,actual⟩
  b24ThisAgencyCountsAsLivingAndPreservation h _ virtue := by
    have person : dualPerson h := virtue.1
    have nonzero : h ≠ (0 : Nat) := by
      rcases person with e | e
      · exact fun z => (by decide : (3 : Nat) ≠ 0) (e.symm.trans z)
      · exact fun z => (by decide : (107 : Nat) ≠ 0) (e.symm.trans z)
    exact ⟨⟨virtue.2.1,.inl virtue.2.1,virtue.2.1⟩,nonzero,virtue.2.1⟩
  b24RationalOriginSufficesForThisEffect _ _ w := w.2

def dualGuardedThroughIV (enabled : Prop) : EthicaClosed.ThroughIVAgency where
  toThroughIVVirtue := {
    toThroughIIIPersistence := (dualEssenceThroughIII enabled).toThroughIIIPersistence
    evaluation := (dualGuardedEvaluation enabled)
    practical := (dualGuardedPractical enabled)
    practicalLaws := (dualGuardedPracticalLaws enabled) }
  agency := (dualEssenceThroughIII enabled).agency
  individuals := (dualEssenceThroughIII enabled).individuals
  constitution := (dualEssenceThroughIII enabled).constitution
  mentalPart := (dualEssenceThroughIII enabled).mentalPart

def dualGuardedEternalAspect (enabled : Prop) : EthicaPartV.EternalAspect (dualEssenceVocabulary enabled) where
  necessityAspectOf i b := featureConceptualEdgeBase.ideatum i = .essence b
  eternallyConceived i := ∃ b, featureConceptualEdgeBase.ideatum i = .essence b
  contributesToMindEssence i h :=
    ∃ b, (dualEssenceVocabulary enabled).directMindObject h b ∧ featureConceptualEdgeBase.ideatum i = .essence b
  mentallyLastsAt h t := ∃ b, (dualEssenceVocabulary enabled).directMindObject h b ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase t b
  personalMemoryAt := compositeEternalAspect.personalMemoryAt
  b22ProjectBodilyEssenceFromWhole := by
    intro g b whole hg _ _ _ _ _
    have ne := (occurrenceIdeaHasThoughtAttribute (Sum.inr b)).1
    exact ⟨Sum.inr b,rfl,.inr ⟨ne,hg.1.1⟩,rfl,⟨b,rfl⟩⟩
  b23SameDirectBodySuppliesEssentialAspect _ b _ direct tag _ := ⟨b,direct,tag⟩

def dualGuardedThroughV (enabled : Prop) : EthicaClosed.ThroughVEternal where
  toThroughIVVirtue := (dualGuardedThroughIV enabled).V
  eternal := (dualGuardedEternalAspect enabled)
  eternalEssenceInPower _ _ _ hg _ _ _ _ := hg.1.1
  humanOrigin := (dualEssenceThroughII13 enabled).humanOrigin
  mindOrigin := (dualEssenceThroughII13 enabled).constitution
  mindPart := (dualEssenceThroughII13 enabled).partInIntellect
  finiteIdeas := (dualEssenceThroughII13 enabled).finiteIdeas
  occurrence := (dualEssenceThroughII13 enabled).occurrences
  mindBody := (dualEssenceThroughII13 enabled).bodilyComposition

/-- The second subject's explicit registrations for V.29 and V.30
are distinct: bodily perception and recognition of oneself in the
eternal aspect are not interchangeable. -/
def dualGuardedRecognition (body self : Prop) (h x : Nat) (i : IdeaCoordinate) : Prop :=
  compositeUnderEternity h x i ∨
  (h = 107 ∧ (x = 107 ∧ self ∨ x = 112 ∧ body) ∧ featureConceptualEdgeBase.ideatum i = .essence x)

def dualGuardedDependence (body self : Prop) (h g : Nat) (i : IdeaCoordinate) : Prop :=
  featureConceptualEdgeBase.InGod g h ∧ featureConceptualEdgeBase.ConceivedThroughGod g h ∧
    ∃ x, dualGuardedRecognition body self h x i ∧ featureConceptualEdgeBase.ConceivedThroughGod g x

def dualGuardedAspectKnowledge (body self : Prop) : EthicaPartV.AspectKnowledge (dualGuardedEternalAspect body) where
  understandsThingUnderEternity := dualGuardedRecognition body self
  throughBodilyDuration h x i := dualGuardedRecognition body self h x i ∧
    featureConceptualEdgeBase.ideatum i = .existence x
  throughBodilyEssence := dualGuardedRecognition body self
  knowsGodThrough := dualGuardedDependence body self
  knowsInGodAndThrough := dualGuardedDependence body self
  b29TemporalGroundAloneCannotExplainThisNecessity _ _ _ knows duration := by
    have tag := knows.elim (fun a => a.2.2) (fun a => a.2.2)
    exact EthicaTarget.noConfusion (tag.symm.trans duration.2)
  b29ExhaustiveConstitutiveRoutes _ _ _ _ _ sees _ _ _ _ := .inr sees
  b30RecognizingDivineDependenceInSameIdea _ b _ _ _ _ _ recog _ inh cH cB :=
    ⟨⟨inh,cH,b,recog,cB⟩,⟨inh,cH,b,recog,cB⟩⟩

def dualGuardedRetainedDerivation (body : Prop) : DerivationBridges (dualEssenceVocabulary body) where
  followsInMind := dualRetainedDerivation.followsInMind
  followsQuaMind := dualRetainedDerivation.followsQuaMind
  b40ScopedDerivation _ _ _ d _ := d
  b40ConclusionRemainsInMind _ _ _ d := .inl (dualRetainedDerivation.b40ConclusionRemainsInMind _ _ _ d)
  b40IntrinsicMarksPreserved := dualRetainedDerivation.b40IntrinsicMarksPreserved

def dualGuardedThroughVKnowledge (body self : Prop) : EthicaClosed.ThroughVEternalKnowledge where
  toThroughVEternal := dualGuardedThroughV body
  aspectKnowledge := dualGuardedAspectKnowledge body self
  derivation := dualGuardedRetainedDerivation body

theorem dualGuardedV30AndIV24SameSecondActor (body self : Prop) (b : body) (s : self) :
    (dualGuardedAspectKnowledge body self).knowsGodThrough (107 : Nat) (0 : Nat) (Sum.inr 112) ∧
    (dualGuardedEternalAspect body).contributesToMindEssence (Sum.inr 112) (107 : Nat) ∧
    (dualGuardedPractical body).properUtilityBasis (107 : Nat) (111 : Nat) ∧
    (dualEssenceAffect body).Suffers (3 : Nat) (5 : Nat) := by
  let F := dualGuardedThroughVKnowledge body self
  have a := dualGuardedOwnEssenceWithSameActualOperation body b
  have god := mixedGodAt (O := Bool)
  have seen := (dualOwnEssenceAccessIffGuard body).mpr b
  have ok := (compositeAdequacyIffNotFragmentary (Sum.inr 112)).mpr (by simp [compositeFragmentaryInput])
  have virtue := ((dualGuardedThroughIV body).IV23 (107 : Nat) (111 : Nat) (Sum.inr 112)
    (.inr rfl) trivial seen a.2.2.1).2 ok
  have utility := ((dualGuardedThroughIV body).V.IV24 (107 : Nat) (111 : Nat)
    (taggedFinite 107 (by decide)) (.inr rfl)).mp virtue |>.2.2.2
  obtain ⟨g,hg,known,_⟩ := F.V30 (107 : Nat) (112 : Nat) (Sum.inr 112) (Sum.inr 107)
    (.inr rfl) trivial a.1 (.inr ⟨rfl,.inl ⟨rfl,s⟩,rfl⟩) (.inr ⟨rfl,.inr ⟨rfl,b⟩,rfl⟩)
  have hg0 : g = (0 : Nat) := hg.1.1
  subst g
  obtain ⟨x,i,direct,tag,_,_,essential,_⟩ := F.E.V23 (107 : Nat) (0 : Nat) (.inr rfl) trivial god
  have ex : x = (112 : Nat) := dualII13ReturnsDifferentBodies.2.1 x direct
  subst x
  have ei := essenceTag i 112 tag
  subst i
  exact ⟨known,essential,utility,a.2.2.2.2⟩

theorem dualGuardedV31NoSecondStepInRetainedDerivation (body : Prop)
    (ps : List IdeaCoordinate) (q : IdeaCoordinate) :
    ¬ (dualGuardedRetainedDerivation body).followsInMind ps q (107 : Nat) := by
  intro step
  exact (by decide : (107 : Nat) ≠ 3) step.2.2


theorem dualGuardedBodilyRecognitionDoesNotSupplySelf (body : Prop) (b : body) :
    dualGuardedRecognition body False (107 : Nat) (112 : Nat) (Sum.inr 112) ∧
    ∀ j, ¬ dualGuardedRecognition body False (107 : Nat) (107 : Nat) j := by
  refine ⟨.inr ⟨rfl,.inr ⟨rfl,b⟩,rfl⟩,?_⟩
  intro j recognition
  rcases recognition with old | new
  · exact (by decide : (107 : Nat) ≠ 3) old.1
  · rcases new.2.1 with impossible | wrong
    · exact impossible.2
    · exact (by decide : (107 : Nat) ≠ 112) wrong.1

theorem dualGuardedV31RetainsFirstDerivation (body self : Prop) :
    (dualGuardedAspectKnowledge body self).knowsGodThrough (3 : Nat) (0 : Nat) (Sum.inr 4) ∧
    (dualEssenceVocabulary body).AdequateIdea (Sum.inr 6) := by
  let F := dualGuardedThroughVKnowledge body self
  have seen : (dualEssenceVocabulary body).perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    .inl (.inl (.inl (.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩)))
  obtain ⟨g,hg,known,_,_,result⟩ := F.V31AdequateDerivation
    (3 : Nat) (4 : Nat) (Sum.inr 4) (Sum.inr 3) (Sum.inr 6) [Sum.inr 4]
    (.inl rfl) trivial (.inl ⟨rfl,rfl⟩)
    (.inl ⟨rfl,.inl rfl,rfl⟩) (.inl ⟨rfl,.inr rfl,rfl⟩)
    compositeActualII40AndIII01Scope.1 (by simp)
    (fun i mem => (List.mem_singleton.mp mem).symm ▸ ⟨seen,compositeCommonSeedAdequate⟩)
  have eq : g = (0 : Nat) := hg.1.1
  subst g
  exact ⟨known,result⟩

def dualGuardedFiniteIntuition (enabled : Prop) (h : Nat) (q : IdeaCoordinate) : Prop :=
  (dualGuardedRetainedDerivation enabled).followsInMind [Sum.inr 4] q h ∧ (dualEssenceAffect enabled).Acts h (dualCausalIdeaMode q)

def dualGuardedEternalSelf (enabled : Prop) (g : Nat) (i : IdeaCoordinate) : Prop :=
  (dualEssenceVocabulary enabled).comprehensiveIdeaOf i g ∧
  featureConceptualEdgeBase.ExistsNecessarily (dualCausalIdeaMode i) ∧
  featureConceptualEdgeBase.InGod g (dualCausalIdeaMode i)

def dualGuardedIntellectualLove (enabled : Prop) : EthicaPartV.IntellectualLove (dualEssenceVocabulary enabled) where
  mindIsFormalCauseQuaEternal := (dualGuardedFiniteIntuition enabled)
  contemplatesSelf h q := (dualGuardedFiniteIntuition enabled) h q ∨ (dualGuardedEternalSelf enabled) h q
  fulfillmentByUnderstanding h q :=
    ((dualGuardedFiniteIntuition enabled) h q ∧ featureIntellectualGain q) ∨ (dualGuardedEternalSelf enabled) h q
  seesCauseAsEternal (h g : Nat) q :=
    (g = 0 ∧ (dualGuardedFiniteIntuition enabled) h q) ∨ (g = h ∧ (dualGuardedEternalSelf enabled) g q)
  notSolelyImaginedAsPresent h q :=
    ((dualGuardedFiniteIntuition enabled) h q ∨ (dualGuardedEternalSelf enabled) h q) ∧ q ≠ (Sum.inl 8 : IdeaCoordinate)
  hasEternalGround := compositeLoveVocabulary.hasEternalGround
  eternalLoveAspect := compositeLoveVocabulary.eternalLoveAspect
  finitePassiveLove h q := (dualEssenceAffect enabled).Suffers h (dualCausalIdeaMode q)
  infinitePerfection := featureConceptualEdgeBase.God
  intellectualInfinity := compositeLoveVocabulary.intellectualInfinity
  representsRestrictedActivity h g q j :=
    (dualGuardedEternalSelf enabled) g j ∧ (dualGuardedFiniteIntuition enabled) h q ∧ (dualEssenceVocabulary enabled).objectiveIncludedIn q j
  directedToHumanQua g h q :=
    ∃ j, (dualGuardedEternalSelf enabled) g j ∧ (dualGuardedFiniteIntuition enabled) h q ∧ (dualEssenceVocabulary enabled).objectiveIncludedIn q j

theorem dualGuardedV36SameActAndVirtueWithDistinctLoveTokens (enabled : Prop) :
    EthicaPartV.IntellectuallyLoves (dualGuardedIntellectualLove enabled) (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    EthicaPartV.IntellectuallyLoves (dualGuardedIntellectualLove enabled) (0 : Nat) (0 : Nat) (Sum.inl 0) ∧
    (dualGuardedIntellectualLove enabled).representsRestrictedActivity (3 : Nat) (0 : Nat) (Sum.inr 6) (Sum.inl 0) ∧
    (dualGuardedPractical enabled).properUtilityBasis (3 : Nat) (106 : Nat) ∧
    (Sum.inr 6 : IdeaCoordinate) ≠ Sum.inl 0 := by
  have active : (dualEssenceAffect enabled).Acts (3 : Nat) (dualCausalIdeaMode (Sum.inr 6)) :=
    dualIII01FirstActionAndPassionWithSecondAction.2.1
  have finite : (dualGuardedFiniteIntuition enabled) 3 (Sum.inr 6) :=
    ⟨compositeActualII40AndIII01Scope.1,active⟩
  have virtue : (dualGuardedEvaluation enabled).VirtuousPower (3 : Nat) (106 : Nat) := by
    have see : (dualEssenceVocabulary enabled).perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
      .inl (.inl (.inl (.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩)))
    have origin : (dualEssenceAgency enabled).causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) :=
      dualIII01FirstActionAndPassionWithSecondAction.1
    exact ((dualGuardedThroughIV enabled).IV23 (3 : Nat) (106 : Nat) (Sum.inr 4)
      (.inl rfl) trivial see origin).2 compositeCommonSeedAdequate
  have utility := ((dualGuardedThroughIV enabled).V.IV24 (3 : Nat) (106 : Nat)
    (taggedFinite 3 (by decide)) (.inl rfl)).mp virtue |>.2.2.2
  have love : EthicaPartV.IntellectuallyLoves (dualGuardedIntellectualLove enabled) (3 : Nat) (0 : Nat) (Sum.inr 6) :=
    ⟨.inl ⟨finite,by unfold featureIntellectualGain; decide⟩,.inl ⟨rfl,finite⟩,.inl finite,fun eq => Sum.noConfusion eq⟩
  obtain ⟨j,whole,isRoot,part⟩ := EthicaPartV.Extended.V36 featureExtendedI
    (dualEssenceThroughII13 enabled).II (dualGuardedIntellectualLove enabled) (3 : Nat) (0 : Nat) (Sum.inr 6)
    (mixedGodAt (O := Bool)) trivial (by change (3 : Nat) ≠ 0; decide) love
    id
    (fun j comp necessary inGod _ =>
      ⟨.inr ⟨comp,necessary,inGod⟩,.inr ⟨rfl,comp,necessary,inGod⟩⟩)
    (by
      intro j _ self
      rcases self with fin | div
      · exact (by decide : (0 : Nat) ≠ 3) fin.1.2.2 |>.elim
      · exact ⟨.inr div,⟨.inr div,fun wrong => (by decide : (0 : Nat) ≠ 8)
          (Sum.inl.inj (div.1.1.symm.trans wrong))⟩,div.1.1⟩)
    (by
      intro _
      obtain ⟨g,hg,_,places,_⟩ := EthicaPartI.Extended.I15 featureExtendedI
      have eq : g = (0 : Nat) := hg.1.1
      subst g
      exact places (3 : Nat) trivial)
    (by
      intro j _ _ _ _ infinite
      have eq : j = (Sum.inl 0 : IdeaCoordinate) := infinite
      subst j
      obtain ⟨root,full,nec,locus⟩ := (dualEssenceThroughII13 enabled).toThroughII.II03 (0 : Nat) (mixedGodAt (O := Bool))
      have id : root = (Sum.inl 0 : IdeaCoordinate) := full.1
      subst root
      exact ⟨⟨full,nec,(locus (0 : Nat)).mpr rfl⟩,finite,⟨⟨(6 : Nat),rfl⟩,rfl⟩⟩)
  have eq : j = (Sum.inl 0 : IdeaCoordinate) := isRoot
  subst j
  exact ⟨love,whole,part,utility,by decide⟩

/-- This register retains the original finite joy/sadness records
and can register the second person's actual bodily capacity change
without classifying that change as joy or as a passion of God. -/
def dualGuardedRegisteredTransition (enabled : Prop) (h : Nat) : Prop :=
  (∃ x : Nat, ∃ t : Bool,
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution h x t .joy ∨
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution h x t .sadness) ∨
  ((dualEssenceVocabulary enabled).human h ∧
    ∃ b : Nat, (dualEssenceVocabulary enabled).directMindObject h b ∧
      (dualEssenceAffect enabled).capacityAt b false < (dualEssenceAffect enabled).capacityAt b true)

theorem dualGuardedWholeCauseOfDivineContributions (enabled : Prop) (g e : Nat) (hg : featureConceptualEdgeBase.God g)
    (c : (dualEssenceAffect enabled).causallyContributes g e) : (dualEssenceAffect enabled).clearFromCauseAlone g e :=
  compositeDivineCausalSubjectScope.contributesOnlyAsEntireCause g e hg c

theorem dualGuardedV17DivineImpassivityOnTheSameActAndLoveModel (enabled : Prop) :
    (∀ e : Nat, ¬ (dualEssenceAffect enabled).Suffers (0 : Nat) e) ∧ ¬ (dualGuardedRegisteredTransition enabled) 0 ∧
    (dualGuardedRegisteredTransition enabled) 107 ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inl 8) ∧
    ¬ (dualEssenceVocabulary enabled).AdequateIdea (Sum.inl 8) ∧
    (dualEssenceAffect enabled).Suffers (3 : Nat) (5 : Nat) ∧
    EthicaPartV.IntellectuallyLoves (dualGuardedIntellectualLove enabled) (3 : Nat) (0 : Nat) (Sum.inr 6) := by
  have scope := EthicaClosed.V17ForRegisteredTransitions featureExtendedI (dualEssenceAffect enabled) (dualGuardedRegisteredTransition enabled)
    (dualGuardedWholeCauseOfDivineContributions enabled)
    (by
      intro g god recorded
      rcases recorded with ⟨e,t,finite⟩ | ⟨person,_,_,_⟩
      · exact compositeDivineCausalSubjectScope.transitionRequiresChangeInDivineExpression
          g e t god finite
      · have eq : (g : Nat) = (0 : Nat) := god.1.1
        subst g
        rcases person with h | h
        · exact ((by decide : (0 : Nat) ≠ 3) h).elim
        · exact ((by decide : (0 : Nat) ≠ 107) h).elim)
    (0 : Nat) (mixedGodAt (O := Bool))
  have shift : dualAffect.capacityAt (112 : Nat) false < dualAffect.capacityAt (112 : Nat) true := by decide
  have reg : (dualGuardedRegisteredTransition enabled) 107 :=
    .inr ⟨.inr rfl,(112 : Nat),.inr ⟨rfl,rfl⟩,shift⟩
  exact ⟨scope.1,scope.2,reg,compositeV17TruthOfPerceptNotAdequacy.2.1,
    compositeV17TruthOfPerceptNotAdequacy.2.2.1,dualIII01FirstActionAndPassionWithSecondAction.2.2.2.1,
    (dualGuardedV36SameActAndVirtueWithDistinctLoveTokens enabled).1⟩


/-- The registered knowledge and the absence of a derivation for the
second subject occur together in the same finite love structure,
not as results about two unrelated interpretations. -/
theorem dualGuardedKnowledgeDoesNotEntailSecondLimitedLove (body self : Prop) (b : body) (s : self) :
    (dualGuardedAspectKnowledge body self).knowsGodThrough (107 : Nat) (0 : Nat) (Sum.inr 112) ∧
    (∀ i, ¬ EthicaPartV.IntellectuallyLoves (dualGuardedIntellectualLove body) (107 : Nat) (0 : Nat) i) ∧
    (dualGuardedPractical body).properUtilityBasis (107 : Nat) (111 : Nat) ∧
    (∀ e : Nat, ¬ (dualEssenceAffect body).Suffers (0 : Nat) e) ∧
    dualGuardedRegisteredTransition body 107 ∧
    (dualEssenceAffect body).Suffers (3 : Nat) (5 : Nat) ∧
    EthicaPartV.IntellectuallyLoves (dualGuardedIntellectualLove body) (3 : Nat) (0 : Nat) (Sum.inr 6) := by
  have sec := dualGuardedV30AndIV24SameSecondActor body self b s
  have scope := dualGuardedV17DivineImpassivityOnTheSameActAndLoveModel body
  refine ⟨sec.1,?_,sec.2.2.1,scope.1,scope.2.2.1,sec.2.2.2,scope.2.2.2.2.2.2⟩
  intro i love
  rcases love.2.1 with finite | selfLove
  · exact dualGuardedV31NoSecondStepInRetainedDerivation body [Sum.inr 4] i finite.2.1
  · exact (by decide : (0 : Nat) ≠ 107) selfLove.1

/-- In the current Part II wrapper every admitted joint affection
requires a productive operation edge from the affected body to
its own operation. That is stronger than bodily participation. -/
theorem jointAffectionRequiresOwnOperativeCause {M : EthicaPartI} {N : Vocabulary M}
    (W : BodyMotion N) (L : InteractionLaws W) (C : AffectionContent W)
    (b e : M.Thing) (o : M.Operation) (joint : W.jointlyDeterminesEffect b e o) :
    M.causes b (.operation b o) :=
  C.b16ParticipantIsKnowledgeRelevantCause b e b o joint (.inl rfl)
    (L.ax1BothNaturesParticipate b e o joint).1

theorem dualSecondBodyCannotCauseItsOwnOperation (o : Bool) :
    ¬ featureConceptualEdgeBase.causes (112 : Nat) (.operation (112 : Nat) o) := by
  change ¬ (((112 = (0 : Nat) ∨ (3 ≤ 112 ∧ 112 = (116 : Nat))) ∨
    (112 = (4 : Nat) ∧ 112 = (4 : Nat) ∧ o = false)) ∨
    (112 = (4 : Nat) ∧ o = true ∧ (112 = (4 : Nat) ∨ 112 = (120 : Nat))))
  simp

/-- Discharge actual II.45 uniformly without modifying the formal
causal structure or asserting recognition qua a finite mind. -/
def dualGuardedEssenceInvolvement (enabled : Prop) : EssenceInvolvementBridges (dualEssenceVocabulary enabled) where
  representsActualEssence := compositeEssenceLaws.representsActualEssence
  involvesAttributeConcept := compositeEssenceLaws.involvesAttributeConcept
  involvesEternalInfiniteDivineEssence := compositeEssenceLaws.involvesEternalInfiniteDivineEssence
  b45ActualModeHasAttributedEssenceIdea := compositeEssenceLaws.b45ActualModeHasAttributedEssenceIdea
  b45KnowledgeOfEffectUnderAttributeInvolvesAttribute := compositeEssenceLaws.b45KnowledgeOfEffectUnderAttributeInvolvesAttribute
  b45AttributeConveysDivineEssence := compositeEssenceLaws.b45AttributeConveysDivineEssence

theorem dualGuardedII45ForEachActualPrimaryIdea (enabled : Prop) (h : Nat)
    (human : (dualEssenceVocabulary enabled).human h) :
    ∃ b j, (dualEssenceVocabulary enabled).directMindObject h b ∧
      (dualEssenceVocabulary enabled).primaryIdeaFor j h ∧
      featureConceptualEdgeBase.ideatum j = .existence b ∧
      (dualGuardedEssenceInvolvement enabled).involvesEternalInfiniteDivineEssence j (0 : Nat) := by
  let F := dualEssenceThroughII13 enabled
  have god := mixedGodAt (O := Bool)
  obtain ⟨b,j,_,finite,primary,tag,own,_,_⟩ := F.II13 h (0 : Nat) human trivial god
  obtain ⟨_,_,_,_,_,divine⟩ := F.II45 (dualGuardedEssenceInvolvement enabled)
    (0 : Nat) b j god finite tag
  exact ⟨b,j,own,primary,tag,divine⟩

/-- No choice of the remaining common-feature relations can
instantiate the existing all-human II.47 context on this carrier:
the obstruction is in II.16 plus II.47's existence of an encounter,
before projecting an adequate feature or choosing a divine seed. -/
theorem dualGuardedLegacyII47ContextImpossible (body self : Prop) :
    ¬ Nonempty (EthicaClosed.ThroughVEternalKnowledge.DivineFeatureContext
      (dualGuardedThroughVKnowledge body self)) := by
  rintro ⟨J⟩
  have god := mixedGodAt (O := Bool)
  have own : (dualEssenceVocabulary body).directMindObject (107 : Nat) (112 : Nat) :=
    .inr ⟨rfl,rfl⟩
  have physical : (dualEssenceVocabulary body).Body (112 : Nat) :=
    compositeBodyAt 112 (by decide) rfl
  obtain ⟨external,op,_,joint,_⟩ :=
    J.knowledge.b47AccessibleConcreteAffection (107 : Nat) (112 : Nat) (0 : Nat)
      (.inr rfl) own physical god
  exact dualSecondBodyCannotCauseItsOwnOperation op
    (jointAffectionRequiresOwnOperativeCause J.motion J.interaction J.content (112 : Nat) external op joint)

def dualScopedEncounterContent (enabled : Prop) :
    EthicaClosed.ThroughIIConstitution.ScopedEncounterContent (dualEssenceThroughII13 enabled) where
  involves i c := ∃ b o, (dualEssenceVocabulary enabled).occurrenceRepresentedBy i b o ∧
    (c = b ∨ (featureConceptualEdgeBase.dependsForKnowledge (.operation b o) c ∧
      featureConceptualEdgeBase.includesInKnowledge (.operation b o) c))
  patientContent b o _ _ rep := ⟨b,o,rep,.inl rfl⟩
  externalContent b _ o _ rep dep inc := ⟨b,o,rep,.inr ⟨dep,inc⟩⟩

def dualScopedCommon (enabled : Prop) : CommonalityVocabulary (dualEssenceVocabulary enabled) where
  hasFeature := compositeCommon.hasFeature
  partOf := compositeCommon.partOf
  featureConceivedWhenBearerIs _ _ _ f _ _ := by
    exact .inr (fun person => by
      rcases person with left | right
      · exact (by decide : (4 : Nat) ≠ 3) (f.1.symm.trans left)
      · exact (by decide : (4 : Nat) ≠ 107) (f.1.symm.trans right))

private theorem dualGuardedPerceptionHasPerson (enabled : Prop) (h : Nat) (i : IdeaCoordinate)
    (seen : (dualEssenceVocabulary enabled).perceivesOccurrenceIdea h i) : dualPerson h := by
  rcases seen with ((old | second) | shared) | guard
  · exact .inl (old.elim And.right And.right)
  · exact .inr second.1
  · exact shared.1
  · exact .inr (dualEssenceAccessHasExactTag guard).1

/-- The common extension feature is projected with its intrinsic
marks as an explicit representational rule. In this profile its
already available divine essence token is distinct from either
actual occurrence image. -/
def dualScopedDivineFeatures (enabled : Prop) :
    EthicaClosed.ThroughIIConstitution.ScopedDivineFeatureLaws (dualEssenceThroughII13 enabled)
      (dualGuardedEssenceInvolvement enabled) (dualScopedEncounterContent enabled) where
  common := dualScopedCommon enabled
  divineFeature _ := (4 : Nat)
  reflectsFeature i a := i = (Sum.inr 0 : IdeaCoordinate) ∧ a = (4 : Nat)
  carriesFeature i a := a = (4 : Nat) ∧ ∃ b o, (dualEssenceVocabulary enabled).occurrenceRepresentedBy i b o
  actualEncounter := by
    intro h b person own _
    rcases person with left | right
    · subst h
      have b4 := dualII13ReturnsDifferentBodies.1 b own
      subst b
      exact ⟨(108 : Nat),false,compositeBodyAt 108 (by decide) rfl,
        .inl (.inl (.inr ⟨by decide,rfl⟩)),.inl rfl⟩
    · subst h
      have b112 := dualII13ReturnsDifferentBodies.2.1 b own
      subst b
      exact ⟨(116 : Nat),true,compositeBodyAt 116 (by decide) rfl,
        .inl (.inl (.inr ⟨by decide,rfl⟩)),.inr ⟨rfl,rfl⟩⟩
  commonAtBothScales _ _ _ := compositeSharedBodyFeature
  markFromContent _ b _ o _ _ _ repr _ _ := ⟨rfl,b,o,repr⟩
  featureExtraction h i a seen mark := by
    have person := dualGuardedPerceptionHasPerson enabled h i seen
    have adequate := (compositeAdequacyIffNotFragmentary (Sum.inr 0)).mpr (by simp [compositeFragmentaryInput])
    exact ⟨Sum.inr 0,⟨rfl,mark.1⟩,.inl (.inr ⟨person,.inr rfl⟩),adequate⟩

theorem dualScopedII47ForBothActualMinds (enabled : Prop) (h : Nat) (human : dualPerson h) :
    (dualEssenceVocabulary enabled).perceivesOccurrenceIdea h (Sum.inr 0) ∧
    (dualEssenceVocabulary enabled).AdequateIdea (Sum.inr 0) := by
  let F := dualEssenceThroughII13 enabled
  obtain ⟨_,_,_,_,_,k,_,_,_,_,_,_,_,_,feature,seen,adequate⟩ :=
    F.II47ThroughScopedEncounter (dualGuardedEssenceInvolvement enabled)
      (dualScopedEncounterContent enabled) (dualScopedDivineFeatures enabled)
      h (0 : Nat) human trivial (mixedGodAt (O := Bool))
  have eq : k = (Sum.inr 0 : IdeaCoordinate) := feature.1
  subst k
  exact ⟨seen,adequate⟩

theorem dualSecondScopedII16NoSelfProduction (enabled : Prop) :
    (dualScopedEncounterContent enabled).involves (Sum.inl 108) (112 : Nat) ∧
    (dualScopedEncounterContent enabled).involves (Sum.inl 108) (116 : Nat) ∧
    ¬ featureConceptualEdgeBase.causes (112 : Nat) (.operation (112 : Nat) true) := by
  let F := dualEssenceThroughII13 enabled
  have c := F.II16FromPatientAndExternalCause (dualScopedEncounterContent enabled)
    (112 : Nat) (116 : Nat) true (Sum.inl 108) (compositeBodyAt 112 (by decide) rfl)
    dualOccurrenceBothMindsReceiveOwnCausalImages.2.1 (.inl (.inl (.inr ⟨by decide,rfl⟩)))
  exact ⟨c.1,c.2,dualSecondBodyCannotCauseItsOwnOperation true⟩

/-- A feature is read under extension only after checking that
the feature profile agrees with extension on the body domain and
that the projected token refers to God's essence. This registers
an interpretation, not that the same numerical token excludes
every other reading. -/
def dualScopedExtensionSeed (body self : Prop) :
    (dualGuardedThroughVKnowledge body self).ScopedAttributeContent
      (dualScopedDivineFeatures body).toScopedFeatureProjection where
  representsAttributeEssence g a k :=
    (dualEssenceVocabulary body).extendsAttribute a ∧
      featureConceptualEdgeBase.ideatum k = .essence g ∧
      ∀ x : Nat, (dualEssenceVocabulary body).Body x →
        ((dualScopedCommon body).hasFeature (4 : Nat) x ↔ featureConceptualEdgeBase.ofAttribute x a)
  alignFeatureContent := by
    intro g k god f
    have gz : g = (0 : Nat) := god.1.1
    have k0 : k = (Sum.inr 0 : IdeaCoordinate) := f.1
    subst g; subst k
    exact ⟨(1 : Nat),rfl,rfl,rfl,fun _ _ => ⟨And.right,fun assigned => ⟨rfl,assigned⟩⟩⟩

theorem dualSecondV31AttributeSeedUsesSeparateEpisode (body self : Prop) (b : body) (s : self) :
    (dualScopedExtensionSeed body self).representsAttributeEssence (0 : Nat) (1 : Nat) (Sum.inr 0) ∧
    (dualGuardedAspectKnowledge body self).knowsGodThrough (107 : Nat) (0 : Nat) (Sum.inr 112) ∧
    (dualEssenceVocabulary body).perceivesOccurrenceIdea (107 : Nat) (Sum.inr 0) ∧
    (dualEssenceVocabulary body).AdequateIdea (Sum.inr 0) ∧
    (Sum.inr 0 : IdeaCoordinate) ≠ Sum.inr 112 ∧
    (Sum.inr 0 : IdeaCoordinate) ≠ Sum.inl 108 ∧
    (∀ q, ¬ (dualGuardedRetainedDerivation body).followsInMind [Sum.inr 0] q (107 : Nat)) := by
  let F := dualGuardedThroughVKnowledge body self
  obtain ⟨g,a,k,hg,ag,known,content,seen,adequate⟩ :=
    F.V31SeedThroughScopedII46 (dualGuardedEssenceInvolvement body) (dualScopedEncounterContent body)
      (dualScopedDivineFeatures body).toScopedFeatureProjection (dualScopedExtensionSeed body self)
      (107 : Nat) (112 : Nat) (116 : Nat) true (Sum.inr 107) (Sum.inr 112) (Sum.inl 108)
      (.inr rfl) trivial (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,.inl ⟨rfl,s⟩,rfl⟩)
      (.inr ⟨rfl,.inr ⟨rfl,b⟩,rfl⟩) (compositeBodyAt 116 (by decide) rfl)
      (.inl (.inl (.inr ⟨by decide,rfl⟩))) dualOccurrenceBothMindsReceiveOwnCausalImages.2.1
      (.inl (.inl dualOccurrenceBothMindsReceiveOwnCausalImages.2.2.2.1))
  have g0 : g = (0 : Nat) := hg.1.1
  have a1 : a = (1 : Nat) := content.1
  subst g; subst a
  have k0 := essenceTag k 0 content.2.1
  subst k
  exact ⟨content,known,seen,adequate,by decide,by decide,
    fun q => dualGuardedV31NoSecondStepInRetainedDerivation body [Sum.inr 0] q⟩

private theorem dualOccurrenceModeNever111 (i : IdeaCoordinate) : occurrenceMode i ≠ (111 : Nat) := by
  cases i with
  | inl n =>
    simp only [occurrenceMode, occurrenceRecode, parallelIdeaMode]
    omega
  | inr n =>
    simp only [occurrenceMode, occurrenceRecode, parallelIdeaMode]
    split
    · decide
    · split
      · decide
      · omega

theorem dualRegisteredIdeaModeNever111 (i : IdeaCoordinate) : dualCausalIdeaMode i ≠ (111 : Nat) := by
  unfold dualCausalIdeaMode
  split
  · exact dualOccurrenceModeNever111 _
  · split <;> exact dualOccurrenceModeNever111 _

private theorem dualOwnNature107Only111 (x : Nat)
    (produced : featureConceptualEdgeBase.EffectFollowsFromNature (107 : Nat) x) :
    x = 111 := by
  rcases produced with divine | finite
  · exact (by decide : (107 : Nat) ≠ 0) divine.1 |>.elim
  · change scopedFiniteNature (107 : Nat) x at finite
    obtain ⟨scope,old | next⟩ := finite
    · change (((107 : Nat) ≠ 0 ∧ x = Nat.succ 107) ∨ ((107 : Nat) = 3 ∧ x = 106)) at old
      rcases old with ⟨_,e⟩ | ⟨wrong,_⟩
      · subst x
        exact (by decide : occurrenceAttribute (107 : Nat) ≠ occurrenceAttribute (108 : Nat)) scope |>.elim
      · exact (by decide : (107 : Nat) ≠ 3) wrong |>.elim
    · exact next.2.trans (by decide)

theorem dualSecondFormalModesNotAdequatelyCaused (enabled : Prop) (i : IdeaCoordinate) :
    ¬ (dualEssenceAffect enabled).AdequateCause (107 : Nat) (dualCausalIdeaMode i) := by
  intro cause
  have own : featureConceptualEdgeBase.EffectFollowsFromNature (107 : Nat) (dualCausalIdeaMode i) := cause.2
  exact dualRegisteredIdeaModeNever111 i (dualOwnNature107Only111 _ own)

theorem dualSecondSeedAndActDoNotSupplyFormalModeCause (body self : Prop) (b : body) (s : self) :
    (dualEssenceVocabulary body).AdequateIdea (Sum.inr 0) ∧
    (dualEssenceAffect body).Acts (107 : Nat) (111 : Nat) ∧
    (∀ i, ¬ (dualEssenceAffect body).AdequateCause (107 : Nat) ((dualEssenceVocabulary body).ideaMode i)) := by
  have seed := dualSecondV31AttributeSeedUsesSeparateEpisode body self b s
  have act := dualGuardedOwnEssenceWithSameActualOperation body b
  exact ⟨seed.2.2.2.1,act.2.2.2.1,dualSecondFormalModesNotAdequatelyCaused body⟩

/-- Common cognition at the same content is narrower than
agreement of producers in all respects. Both mental effects
must have the same accessible adequate idea as their trace. -/
def GuardedReasonAt (enabled : Prop) (h effect : Nat) (i : IdeaCoordinate) : Prop :=
  (dualEssenceVocabulary enabled).human h ∧
  (dualEssenceVocabulary enabled).perceivesOccurrenceIdea h i ∧
  (dualEssenceVocabulary enabled).AdequateIdea i ∧
  (dualEssenceAgency enabled).causedThroughIdea h i effect

theorem dualGuardedCommonIdeaTwoDistinctActs (enabled : Prop) :
    GuardedReasonAt enabled 3 106 (Sum.inr 0) ∧
    GuardedReasonAt enabled 107 111 (Sum.inr 0) ∧
    (dualGuardedPractical enabled).properUtilityBasis (3 : Nat) (106 : Nat) ∧
    (dualGuardedPractical enabled).properUtilityBasis (107 : Nat) (111 : Nat) ∧
    (106 : Nat) ≠ 111 := by
  let F := dualGuardedThroughIV enabled
  have trace (h : Nat) (person : dualPerson h) : ∃ e, GuardedReasonAt enabled h e (Sum.inr 0) := by
    obtain ⟨seen,adequate⟩ := dualScopedII47ForBothActualMinds enabled h person
    obtain ⟨e,origin⟩ := ((dualEssenceThroughIII enabled).III01 h (Sum.inr 0) person trivial seen).1
    exact ⟨e,person,seen,adequate,origin⟩
  obtain ⟨e,left⟩ := trace 3 (.inl rfl)
  obtain ⟨f,right⟩ := trace 107 (.inr rfl)
  have ee : e = (106 : Nat) := by
    obtain ⟨_,_,got⟩ := left.2.2.2
    rcases got with ⟨_,_,(good | bad)⟩ | ⟨other,_,_,_⟩
    · exact good.2
    · exact ((compositeAdequacyIffNotFragmentary _).mp left.2.2.1 bad.1).elim
    · exact ((by decide : (3 : Nat) ≠ 107) other).elim
  have ff : f = (111 : Nat) := by
    obtain ⟨_,_,got⟩ := right.2.2.2
    rcases got with ⟨other,_,_⟩ | ⟨_,_,_,eq⟩
    · exact ((by decide : (107 : Nat) ≠ 3) other).elim
    · exact eq
  subst e; subst f
  have lv := (F.IV23 (3 : Nat) (106 : Nat) (Sum.inr 0) (.inl rfl) trivial left.2.1 left.2.2.2).2 left.2.2.1
  have rv := (F.IV23 (107 : Nat) (111 : Nat) (Sum.inr 0) (.inr rfl) trivial right.2.1 right.2.2.2).2 right.2.2.1
  exact ⟨left,right,((F.V.IV24 (3 : Nat) (106 : Nat) (taggedFinite 3 (by decide)) (.inl rfl)).mp lv).2.2.2,
    ((F.V.IV24 (107 : Nat) (111 : Nat) (taggedFinite 107 (by decide)) (.inr rfl)).mp rv).2.2.2,by decide⟩

/-- The thought product of 107 cannot be substituted for a
predecessor of 3 in the legacy IV.31c explanation of usefulness. -/
theorem dualIV35ThoughtProductNotCounterpartPredecessor
    (w : Bool) (n p : featureConceptualEdgeBase.FiniteOperativeState w)
    (person : n.val.1 = (3 : Nat)) (product : p.val.1 = (103 : Nat)) :
    ¬ featureConceptualEdgeBase.FiniteOperativePredecessor w p n := by
  intro edge
  have impossible : featureConceptualEdgeBase.determinesThis (103 : Nat) (3 : Nat) n.val.2 :=
    product ▸ person ▸ edge.2.2
  change (103 = (0 : Nat)) ∨ (3 ≤ (3 : Nat) ∧ 103 = occurrenceNext 3) at impossible
  have next : occurrenceNext 3 = 7 := by decide
  rw [next] at impossible
  omega

def DualGuardedConcern (enabled : Prop) (plan : Nat → Nat → IdeaCoordinate → Nat → Prop)
    (h k : Nat) (i : IdeaCoordinate) : Prop :=
  ∃ act, GuardedReasonAt enabled h act i ∧
    (dualEssenceVocabulary enabled).perceivesOccurrenceIdea k i ∧ plan h k i act

theorem dualGuardedIV37SharedReasonStillNeedsActualPlan (enabled : Prop) :
    DualGuardedConcern enabled
      (fun h k i e => h = 3 ∧ k = 107 ∧ i = Sum.inr 0 ∧ e = 106) 3 107 (Sum.inr 0) ∧
    ¬ DualGuardedConcern enabled (fun _ _ _ _ => False) 3 107 (Sum.inr 0) ∧
    GuardedReasonAt enabled 107 111 (Sum.inr 0) := by
  have a := dualGuardedCommonIdeaTwoDistinctActs enabled
  exact ⟨⟨106,a.1,a.2.1.2.1,rfl,rfl,rfl,rfl⟩,fun ⟨_,_,_,noPlan⟩ => noPlan,a.2.1⟩

def dualGuardedHighestGoodAccess (enabled : Prop) :
    (dualEssenceThroughII13 enabled).ScopedCommonGoodLaws (dualScopedDivineFeatures enabled).toScopedFeatureProjection where
  comprehensiveDisclosesDivineObject := by
    intro g i _ whole
    have iz : i = (Sum.inl 0 : IdeaCoordinate) := whole.1
    have gz : g = (0 : Nat) := whole.2
    subst i; subst g
    rfl
  accessToDivineObjectFromFeature := by
    intro h g k i _ person _ _ _ whole _ _
    have iz : i = (Sum.inl 0 : IdeaCoordinate) := whole.1
    subst i
    exact ⟨.inl (.inr ⟨person,.inl rfl⟩),
      (compositeAdequacyIffNotFragmentary _).mpr (by simp [compositeFragmentaryInput])⟩

theorem dualGuardedIV36SharedCognitiveMaximumOnSameScope (enabled : Prop) :
    ∀ h : Nat, dualPerson h →
      (dualEssenceThroughII13 enabled).cognitiveCandidate h (Sum.inl 0) ∧
        ∀ q, (dualEssenceThroughII13 enabled).cognitiveCandidate h q →
        (dualEssenceThroughII13 enabled).cognitiveAtMost q (Sum.inl 0) := by
  let F := dualEssenceThroughII13 enabled
  obtain ⟨i,tag,same⟩ := F.IV36FromScopedCommonFeature (dualGuardedEssenceInvolvement enabled)
    (dualScopedEncounterContent enabled) (dualScopedDivineFeatures enabled)
    (dualGuardedHighestGoodAccess enabled) (0 : Nat) (mixedGodAt (O := Bool))
  have eq := existenceTag i 0 tag
  subst i
  exact fun h who => same h who trivial

/-- The two adequate tokens about the same substance tie in
this ranking. The original comprehensive idea is not identified
with its distinct essence-tagged cognitive alternative. -/
theorem dualGuardedIV36CognitiveMaximumNotTokenUnique (enabled : Prop) (h : Nat)
    (who : dualPerson h) :
    (dualEssenceThroughII13 enabled).cognitiveCandidate h (Sum.inl 0) ∧
    (dualEssenceThroughII13 enabled).cognitiveCandidate h (Sum.inr 0) ∧
    (∀ q, (dualEssenceThroughII13 enabled).cognitiveCandidate h q →
      (dualEssenceThroughII13 enabled).cognitiveAtMost q (Sum.inr 0)) ∧
    (Sum.inl 0 : IdeaCoordinate) ≠ Sum.inr 0 := by
  let F := dualEssenceThroughII13 enabled
  have ess := dualScopedII47ForBothActualMinds enabled h who
  have maximal : ∀ q, F.cognitiveCandidate h q → F.cognitiveAtMost q (Sum.inr 0) :=
    fun _ _ _ => (mixedGodAt (O := Bool)).1
  exact ⟨(dualGuardedIV36SharedCognitiveMaximumOnSameScope enabled h who).1,
    ⟨ess.1,trivial,ess.2⟩,maximal,by decide⟩

theorem dualGuardedIV36SameMaximumDespiteDifferentAvailableIdeas (enabled : Prop) :
    (dualEssenceThroughII13 enabled).cognitiveCandidate (3 : Nat) (Sum.inr 4) ∧
    ¬ (dualEssenceThroughII13 enabled).cognitiveCandidate (107 : Nat) (Sum.inr 4) := by
  have seen : (dualEssenceVocabulary enabled).perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    .inl (.inl (.inl (.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩)))
  refine ⟨⟨seen,trivial,compositeCommonSeedAdequate⟩,?_⟩
  rintro ⟨(((base | reflex) | distinct) | shared) | own,_,_⟩
  · exact (by decide : (107 : Nat) ≠ 3) base.2
  · exact (by decide : (107 : Nat) ≠ 3) reflex.2
  · exact Sum.noConfusion distinct.2
  · rcases shared.2 with impossible | zero
    · exact Sum.noConfusion impossible
    · exact (by decide : (4 : Nat) ≠ 0) (Sum.inr.inj zero)
  · exact (by decide : (Sum.inr 4 : IdeaCoordinate) ≠ Sum.inr 112) (dualEssenceAccessHasExactTag own).2

/-- An exact conflict of the original Agreement record with the
guarded evaluation, not merely a missing positive witness. -/
theorem dualGuardedLegacyAgreementImpossible (enabled : Prop) :
    ¬ Nonempty (EthicaPartIV.Agreement (dualGuardedEvaluation enabled) (dualEssenceConatus enabled)) := by
  rintro ⟨L⟩
  have hg := mixedGodAt (O := Bool)
  have excludes := ((dualEssenceThroughII13 enabled).toThroughII.II06 (0 : Nat) (3 : Nat) (2 : Nat)
    hg trivial (featureExplicitNonDivineMode 3 (by decide)) rfl ⟨by decide,rfl⟩).2.1
      (1 : Nat) (by change (1 : Nat) ≠ 2; decide)
  have good : (dualGuardedEvaluation enabled).Good (3 : Nat) (4 : Nat) := compositeActualOwnBodyHelpful
  obtain ⟨o,_,effect⟩ := L.b29EvaluationRequiresAnActualPowerChange (3 : Nat) (4 : Nat) (.inl good)
  exact excludes (L.b29PowerChangeUsesSameFormalAttribute (0 : Nat) (3 : Nat) (4 : Nat) (1 : Nat) o
    hg ⟨by decide,rfl⟩ effect)

def dualGuardedBodilyEvaluations (enabled : Prop) : (dualGuardedThroughIV enabled).BodilyEvaluations where
  covered h x := (dualGuardedEvaluation enabled).Good h x ∨ (dualGuardedEvaluation enabled).Bad h x
  witnessed h x judgment := by
    obtain ⟨b,o,trace,bodyExt,sourceExt⟩ := dualBodilyEvaluations.witnessed h x judgment
    exact ⟨b,o,⟨trace.ownBody,trace.body,trace.sourceBody,trace.occurs,trace.source⟩,bodyExt,sourceExt⟩

theorem dualGuardedIV29BothBodilyBranches (enabled : Prop) :
    (dualGuardedEvaluation enabled).Good (3 : Nat) (4 : Nat) ∧
    (dualGuardedEvaluation enabled).Bad (3 : Nat) (108 : Nat) ∧
    ∀ h x, (dualGuardedBodilyEvaluations enabled).covered h x →
      ∃ b o a, featureConceptualEdgeBase.AttributeOf a (0 : Nat) ∧
        (dualEssenceVocabulary enabled).extendsAttribute a ∧
        featureConceptualEdgeBase.ofAttribute b a ∧ featureConceptualEdgeBase.ofAttribute x a ∧
        (dualEssenceVocabulary enabled).directMindObject h b ∧
        (dualEssenceVocabulary enabled).objectOccurrence b o ∧
        featureConceptualEdgeBase.causes x (.operation b o) :=
  ⟨dualIV29BothBranchEvaluationsOnTheSameAgency.1,dualIV29BothBranchEvaluationsOnTheSameAgency.2.1,
    fun h x covered => (dualGuardedThroughIV enabled).IV29ForCoveredEvaluations
      (dualGuardedBodilyEvaluations enabled) (0 : Nat) h x (mixedGodAt (O := Bool)) covered⟩

theorem dualGuardedSecondBodyEssenceIsANewAccessIffGuard (enabled : Prop) :
    (dualGuardedThroughIV enabled).NewAdequateAccess (dualEssenceVocabulary False)
      (107 : Nat) (Sum.inr 112) ↔ enabled := by
  constructor
  · intro gain
    exact (dualOwnEssenceAccessIffGuard enabled).mp gain.2.1
  · intro active
    exact ⟨fun prior => (dualOwnEssenceAccessIffGuard False).mp prior,
      (dualOwnEssenceAccessIffGuard enabled).mpr active,
      (compositeAdequacyIffNotFragmentary _).mpr (by simp [compositeFragmentaryInput])⟩

/-- Giving access to the designated common token is not an
explanation of NEW access when the recipient already has it.
Here we do not identify every purpose of aid with acquisition. -/
theorem dualGuardedCommonPlanAndDistinctAccessGain (enabled : Prop)
    (active : enabled) :
    DualGuardedConcern enabled
      (fun h k i e => h = 3 ∧ k = 107 ∧ i = Sum.inr 0 ∧ e = 106) 3 107 (Sum.inr 0) ∧
    ¬ (dualGuardedThroughIV enabled).NewAdequateAccess (dualEssenceVocabulary False)
      (107 : Nat) (Sum.inr 0) ∧
    (dualGuardedThroughIV enabled).NewAdequateAccess (dualEssenceVocabulary False)
      (107 : Nat) (Sum.inr 112) :=
  ⟨(dualGuardedIV37SharedReasonStillNeedsActualPlan enabled).1,
    (dualGuardedThroughIV enabled).noNewAdequateAccessIfAlreadyPerceived (dualEssenceVocabulary False)
      (107 : Nat) (Sum.inr 0) (dualScopedII47ForBothActualMinds False 107 (.inr rfl)).1,
    (dualGuardedSecondBodyEssenceIsANewAccessIffGuard enabled).mpr active⟩

def dualGuardedRegulation (enabled : Prop) (coupled : Bool) :
    (dualEssenceThroughIII enabled).ScopedAffectRegulation where
  pressure _ e t := featurePressure coupled t e
  linkedResponse (h e r : Nat) s t :=
    coupled = true ∧ h = 3 ∧ e = 5 ∧ r = 106 ∧ s = false ∧ t = true
  linkedActiveResponseReducesPressure := by
    intro h e r s t _ _ link
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := link
    decide

theorem dualGuardedNoAdequateRetroactiveOriginOfPassion (enabled : Prop) (j : IdeaCoordinate)
    (seen : (dualEssenceVocabulary enabled).perceivesOccurrenceIdea (3 : Nat) j)
    (good : (dualEssenceVocabulary enabled).AdequateIdea j) :
    ¬ (dualEssenceAgency enabled).causedThroughIdea (3 : Nat) j (5 : Nat) :=
  (dualEssenceThroughIII enabled).V03NoRetroactiveAdequateOrigin
    (3 : Nat) (5 : Nat) j (.inl rfl) trivial
    dualIII01FirstActionAndPassionWithSecondAction.2.2.2.1 seen good

theorem dualGuardedV03WithAndWithoutRegulationOnSameEffects (enabled : Prop) :
    (dualEssenceAffect enabled).Suffers (3 : Nat) (5 : Nat) ∧
    (dualEssenceAffect enabled).Acts (3 : Nat) (106 : Nat) ∧
    (5 : Nat) ≠ 106 ∧
    (dualGuardedRegulation enabled true).pressure (3 : Nat) (5 : Nat) true <
      (dualGuardedRegulation enabled true).pressure (3 : Nat) (5 : Nat) false ∧
    ¬ ((dualGuardedRegulation enabled false).pressure (3 : Nat) (5 : Nat) true <
      (dualGuardedRegulation enabled false).pressure (3 : Nat) (5 : Nat) false) ∧
    GuardedReasonAt enabled 107 111 (Sum.inr 0) := by
  let F := dualEssenceThroughIII enabled
  have common := dualGuardedCommonIdeaTwoDistinctActs enabled
  have scope := F.V03WithDistinctLinkedResponse (dualGuardedRegulation enabled true)
    (3 : Nat) (5 : Nat) (106 : Nat) (Sum.inl 8) (Sum.inr 0) false true (.inl rfl) trivial
    dualIII01FirstActionAndPassionWithSecondAction.2.2.2.1
    dualIII01FirstActionAndPassionWithSecondAction.2.2.1 common.1.2.1 common.1.2.2.1
    common.1.2.2.2 ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨scope.2.1,scope.2.2.1,scope.2.2.2.1,scope.2.2.2.2,Nat.lt_irrefl 2,common.2.1⟩


/-- Registration of local orders keeps actual finite causal order
and actual finite apprehension as separate ingredients. No clause
extends a mind's perceptions just to fill a causal diagram. -/
def dualGuardedAffectOrder (enabled : Prop) :
    EthicaClosed.ThroughII.LocalAffectParallelism (dualEssenceThroughII13 enabled).toThroughII where
  belongsToBody (b x : Nat) :=
    (b = 4 ∧ (x = 4 ∨ x = 8)) ∨ (b = 112 ∧ (x = 112 ∨ x = 108))
  contemplatedBy := (dualEssenceVocabulary enabled).perceivesOccurrenceIdea
  bodilyOrderHere _ x y := featureConceptualEdgeBase.causes x (.existence y)
  thoughtOrderHere _ i j := (dualEssenceVocabulary enabled).ideaConnection i j
  scopedBodyChainIsTaggedCausalOrder _ _ _ _ _ := Iff.rfl
  scopedThoughtChainIsThisIdeaOrder _ _ _ _ _ := Iff.rfl

def dualGuardedAttribution (enabled : Prop) : EthicaPartIII.AttrDeterminationBridges (dualEssenceVocabulary enabled) where
  bodyDeterminesThinking b i := featureConceptualEdgeBase.causes b (.existence (dualCausalIdeaMode i))
  thinkingDeterminesBody i b o := featureConceptualEdgeBase.causes (dualCausalIdeaMode i) (.operation b o)
  b02AttributesDistinct := compositeAttributeDetermination.b02AttributesDistinct
  b02CrossEffectWouldUseBodyAttribute := by
    intro g d a i hg body ga ext da edge
    change featureConceptualEdgeBase.causes d (.existence (dualCausalIdeaMode i)) at edge
    rw [dualIdeaModeAsSwap] at edge
    have formal := compositeAttributeDetermination.b02CrossEffectWouldUseBodyAttribute
      g d a (dualIdeaSwap i) hg body ga ext da edge
    change (dualEssenceVocabulary enabled).formalCauseAsAttribute g a (.existence (dualCausalIdeaMode i))
    rw [dualIdeaModeAsSwap]
    exact formal
  b02ReverseEffectWouldUseThoughtAttribute := by
    intro g d a i o hg ht origin edge
    change (dualEssenceVocabulary enabled).formalCauseAsAttribute g a (.existence (dualCausalIdeaMode i)) at origin
    change featureConceptualEdgeBase.causes (dualCausalIdeaMode i) (.operation d o) at edge
    rw [dualIdeaModeAsSwap] at origin edge
    exact compositeAttributeDetermination.b02ReverseEffectWouldUseThoughtAttribute
      g d a (dualIdeaSwap i) o hg ht origin edge

private theorem dualGuardedSecondDoesNotSeeExistencePrimary (enabled : Prop) :
    ¬ (dualGuardedAffectOrder enabled).contemplatedBy (107 : Nat) (Sum.inl 112) := by
  intro seen
  rcases seen with (((base | reflex) | image) | shared) | own
  · exact (by decide : (107 : Nat) ≠ 3) base.2
  · exact (by decide : (107 : Nat) ≠ 3) reflex.2
  · exact (by decide : (Sum.inl 112 : IdeaCoordinate) ≠ Sum.inl 108) image.2
  · rcases shared.2 with iz | ie
    · exact (by decide : (Sum.inl 112 : IdeaCoordinate) ≠ Sum.inl 0) iz
    · exact Sum.noConfusion ie
  · exact Sum.noConfusion (dualEssenceAccessHasExactTag own).2

theorem dualGuardedV01FormalEdgeButNotTwoContemplatedIdeas (enabled : Prop) :
    (dualGuardedAffectOrder enabled).bodilyOrderHere (112 : Nat) (112 : Nat) (108 : Nat) ∧
    (dualGuardedAffectOrder enabled).thoughtOrderHere (107 : Nat) (Sum.inl 112) (Sum.inl 108) ∧
    featureConceptualEdgeBase.causes (dualCausalIdeaMode (Sum.inl 112))
      (.existence (dualCausalIdeaMode (Sum.inl 108))) ∧
    (dualGuardedAffectOrder enabled).contemplatedBy (107 : Nat) (Sum.inl 108) ∧
    ¬ (dualGuardedAffectOrder enabled).contemplatedBy (107 : Nat) (Sum.inl 112) ∧
    ¬ (dualGuardedAttribution enabled).bodyDeterminesThinking (112 : Nat) (Sum.inl 112) ∧
    ¬ (dualGuardedAttribution enabled).thinkingDeterminesBody (Sum.inl 112) (112 : Nat) true := by
  let F := (dualEssenceThroughII13 enabled).toThroughII
  have order := (EthicaPartII.Extended.II07Tagged F.I F.II (112 : Nat) (.existence (108 : Nat))
    (Sum.inl 112) (Sum.inl 108) rfl rfl).mp dualOccurrenceBodilyEdge
  have cross := F.III02 (dualGuardedAttribution enabled) (112 : Nat) (Sum.inl 112) true
    (compositeBodyAt 112 (by decide) rfl) trivial trivial
  exact ⟨dualOccurrenceBodilyEdge,order,dualOccurrenceBothMindsReceiveOwnCausalImages.2.2.2.2.2,
    .inl (.inl dualOccurrenceBothMindsReceiveOwnCausalImages.2.2.2.1),
    dualGuardedSecondDoesNotSeeExistencePrimary enabled,cross⟩

/-- Operation and actual time remain different coordinates even
though both are Boolean on this carrier. -/
def dualGuardedDatedAffection (enabled : Prop) (h b : Nat) (t : Bool) : Prop :=
  (dualEssenceVocabulary enabled).directMindObject h b ∧
  featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase t b ∧
  ∃ (o : Bool) (i : IdeaCoordinate),
    (dualEssenceVocabulary enabled).objectOccurrence b o ∧
    (dualEssenceVocabulary enabled).occurrenceRepresentedBy i b o ∧
    (dualEssenceVocabulary enabled).perceivesOccurrenceIdea h i

def dualGuardedTemporalMind (enabled : Prop) : EthicaPartV.TemporalMind (dualEssenceVocabulary enabled) where
  bodyEnduresAt b t := featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase t b
  imaginesAt (h x : Nat) t := ImaginesAt compositeParts compositeImagination h x t ∨
    (h = 107 ∧ x = 116 ∧ t = false ∧ dualGuardedDatedAffection enabled h 112 t)
  recallsAt := compositeImagination.remembersAt
  marksActualBodilyAffectionAt := dualGuardedDatedAffection enabled
  b21ImaginationRequiresActualAffection := by
    intro h x b t own image
    rcases image with old | new
    · obtain ⟨i,seen,c,o,direct,_,live,rep,_,_⟩ := old
      have hc : h = (3 : Nat) := direct.1
      subst h
      have eq := (dualII13ReturnsDifferentBodies.1 b own).trans direct.2.symm
      subst b
      exact ⟨own,live,o,i,.inl rep.2,.inl rep,.inl (.inl (.inl seen))⟩
    · obtain ⟨rfl,_,_,hit⟩ := new
      have eq := dualII13ReturnsDifferentBodies.2.1 b own
      subst b
      exact hit
  b21RecallRequiresActualAffection := by
    intro h x b t own recall
    obtain ⟨_,rfl,i,see,_⟩ := recall
    have hc : h = (3 : Nat) := see.elim And.right And.right
    subst h
    have hb := dualII13ReturnsDifferentBodies.1 b own
    subst b
    exact ⟨own,.inr (.inl rfl),false,Sum.inl 8,.inl rfl,.inl ⟨rfl,rfl⟩,
      .inl (.inl dualOccurrenceBothMindsReceiveOwnCausalImages.2.2.1)⟩
  b21ActualBodilyAffectionRequiresSameDuration _ _ _ hit := hit.2.1

theorem dualGuardedV21DifferentDurationsAcrossTheSameTwoMinds (enabled : Prop) :
    (dualGuardedTemporalMind enabled).recallsAt (3 : Nat) (108 : Nat) true ∧
    (dualGuardedTemporalMind enabled).bodyEnduresAt (4 : Nat) true ∧
    (dualGuardedTemporalMind enabled).imaginesAt (107 : Nat) (116 : Nat) false ∧
    (dualGuardedTemporalMind enabled).bodyEnduresAt (112 : Nat) false ∧
    ∀ x : Nat, ¬ (dualGuardedTemporalMind enabled).recallsAt (107 : Nat) x true ∧
      ¬ (dualGuardedTemporalMind enabled).imaginesAt (107 : Nat) x true := by
  let W := dualGuardedTemporalMind enabled
  have own1 : (dualEssenceVocabulary enabled).directMindObject (3 : Nat) (4 : Nat) := .inl ⟨rfl,rfl⟩
  have own2 : (dualEssenceVocabulary enabled).directMindObject (107 : Nat) (112 : Nat) := .inr ⟨rfl,rfl⟩
  have recall := compositeActualDelayedTraceAndAssociation.2.2.2.2
  have image : W.imaginesAt (107 : Nat) (116 : Nat) false :=
    .inr ⟨rfl,rfl,rfl,own2,.inl (.inr rfl),true,Sum.inl 108,.inr ⟨rfl,rfl⟩,
      dualOccurrenceBothMindsReceiveOwnCausalImages.2.1,
      .inl (.inl dualOccurrenceBothMindsReceiveOwnCausalImages.2.2.2.1)⟩
  have noLate : ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (112 : Nat) := by
    change ¬ ((112 < 3 ∨ true = false) ∨ 112 = 4 ∨ 112 = 8)
    decide
  refine ⟨recall,(EthicaPartV.V21 W (3 : Nat) (4 : Nat) (108 : Nat) true own1).2 recall,image,
    (EthicaPartV.V21 W (107 : Nat) (112 : Nat) (116 : Nat) false own2).1 image,?_⟩
  intro x
  have late := EthicaPartV.V21 W (107 : Nat) (112 : Nat) x true own2
  exact ⟨fun r => noLate (late.2 r),fun im => noLate (late.1 im)⟩

theorem dualGuardedV23EternalEssenceDoesNotGiveLateRecollection (enabled : Prop) :
    featureConceptualEdgeBase.ExistsNecessarily (dualCausalIdeaMode (Sum.inr 112)) ∧
    (dualGuardedEternalAspect enabled).contributesToMindEssence (Sum.inr 112) (107 : Nat) ∧
    ¬ (dualGuardedEternalAspect enabled).personalMemoryAt (107 : Nat) true := by
  let F := dualGuardedThroughV enabled
  obtain ⟨b,i,direct,tag,_,_,ess,necessary⟩ :=
    F.V23 (107 : Nat) (0 : Nat) (.inr rfl) trivial (mixedGodAt (O := Bool))
  have hb := dualII13ReturnsDifferentBodies.2.1 b direct
  subst b
  have hi := essenceTag i 112 tag
  subst i
  refine ⟨necessary,ess,?_⟩
  rintro ⟨x,recall⟩
  exact ((dualGuardedV21DifferentDurationsAcrossTheSameTwoMinds enabled).2.2.2.2 x).1 recall

/-- Both episodes have dated readings of a selected contribution.
The second contributing image is early, not a later recall. -/
theorem dualGuardedIII18TwoExactEpisodes (enabled : Prop) :
    let W := dualGuardedTemporalMind enabled
    let N := dualEssenceVocabulary enabled
    W.imaginesAt (3 : Nat) (120 : Nat) true ∧
    W.imaginesAt (107 : Nat) (116 : Nat) false ∧
    N.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) true ∧
    N.occurrenceRepresentedBy (Sum.inl 108) (112 : Nat) true ∧
    ∀ (contribution : Nat → Nat → Nat → Bool → Bool → IdeaCoordinate → Nat),
      (∃ v w : EthicaClosed.ThroughIIIEmbodied.DatedEpisodeView
          (3 : Nat) (4 : Nat) (120 : Nat) true true (Sum.inl 8 : IdeaCoordinate),
        v.reference = .past ∧ w.reference = .future ∧ v.doubt ∧ ¬ w.doubt ∧
        contribution 3 4 120 v.component true (Sum.inl 8) =
          contribution 3 4 120 w.component true (Sum.inl 8)) ∧
      (∃ v w : EthicaClosed.ThroughIIIEmbodied.DatedEpisodeView
          (107 : Nat) (112 : Nat) (116 : Nat) true false (Sum.inl 108 : IdeaCoordinate),
        v.reference = .present ∧ w.reference = .future ∧ ¬ v.doubt ∧ w.doubt ∧
        contribution 107 112 116 v.component false (Sum.inl 108) =
          contribution 107 112 116 w.component false (Sum.inl 108)) ∧
      ¬ W.imaginesAt (107 : Nat) (116 : Nat) true := by
  have temporal := dualGuardedV21DifferentDurationsAcrossTheSameTwoMinds enabled
  refine ⟨.inl compositeActualDelayedTraceAndAssociation.2.2.2.1,temporal.2.2.1,
    .inl compositeOperation120.represents,dualOccurrenceBothMindsReceiveOwnCausalImages.2.1,?_⟩
  intro contribution
  refine ⟨?_,?_,(temporal.2.2.2.2 116).2⟩
  · let v : EthicaClosed.ThroughIIIEmbodied.DatedEpisodeView
        (3 : Nat) (4 : Nat) (120 : Nat) true true (Sum.inl 8 : IdeaCoordinate) :=
      ⟨.past,true,rfl,True⟩
    let w : EthicaClosed.ThroughIIIEmbodied.DatedEpisodeView
        (3 : Nat) (4 : Nat) (120 : Nat) true true (Sum.inl 8 : IdeaCoordinate) :=
      ⟨.future,true,rfl,False⟩
    exact ⟨v,w,rfl,rfl,trivial,id,
      (EthicaClosed.ThroughIIIEmbodied.III18EpisodeContribution v w contribution).2⟩
  · let v : EthicaClosed.ThroughIIIEmbodied.DatedEpisodeView
        (107 : Nat) (112 : Nat) (116 : Nat) true false (Sum.inl 108 : IdeaCoordinate) :=
      ⟨.present,true,rfl,False⟩
    let w : EthicaClosed.ThroughIIIEmbodied.DatedEpisodeView
        (107 : Nat) (112 : Nat) (116 : Nat) true false (Sum.inl 108 : IdeaCoordinate) :=
      ⟨.future,true,rfl,True⟩
    exact ⟨v,w,rfl,rfl,id,trivial,
      (EthicaClosed.ThroughIIIEmbodied.III18EpisodeContribution v w contribution).2⟩

/-- Transport the comparison contracts, not the old image-only
isolation condition, to the operation selected for target 108. -/
def compositeTarget108EpisodeLaws :
    @EthicaClosed.ThroughIIIEmbodied.EpisodeComparison.Laws Nat Bool Bool IdeaCoordinate CompositeViewpoint
      3 4 108 false true (Sum.inl 8) where
  comparable a c := (compositePerspectiveComparison.attends (3 : Nat) (108 : Nat) (Sum.inl 8) true a ∧
    compositePerspectiveComparison.attends (3 : Nat) (108 : Nat) (Sum.inl 8) true c) ∧
    compositePerspectiveComparison.otherwiseComparable (3 : Nat) (108 : Nat) (Sum.inl 8) true a c
  placedOnSide := compositePerspectiveComparison.placedOnSide (3 : Nat) (108 : Nat) true
  presentsNow := compositePerspectiveComparison.presentsNowIn (3 : Nat) (108 : Nat) true
  excludesNow := compositePerspectiveComparison.excludesNowIn (3 : Nat) (108 : Nat) true
  lessExcluding := compositePerspectiveComparison.lessExcluding (3 : Nat) (108 : Nat) true
  strongerImage := compositePerspectiveComparison.strongerImage (3 : Nat) (Sum.inl 8) true
  strongerAffect := compositePerspectiveComparison.strongerAffect (3 : Nat) (Sum.inl 8) true
  extentOfTemporalExclusion := by
    intro v w a c now other first second _
    rw [now] at first
    exact compositePerspectiveComparison.timeSideSuppliesExclusion (3 : Nat) (108 : Nat) (Sum.inl 8) true a c
      w.reference other first second rfl
  presentComparedToExclusion := compositePerspectiveComparison.presentComparedToExclusion (3 : Nat) (108 : Nat) true
  lessExclusionStrengthensImage _ _ _ order := order
  imageStrengthTransfersToAffect _ _ _ order := Nat.mul_lt_mul_of_pos_left order (by decide)

def compositeTarget108FutureSupport (view : CompositeViewpoint) : Prop :=
  (view = .nearFuture ∨ view = .farFuture) ∧
  compositeImagination.remembersAt (3 : Nat) (108 : Nat) true

/-- In the II.44 corollary's scholium, a cue may support a dated
image without making its referent occur at that date. Here the
II.18 witness recalls 108 via 120; the label is independently supplied. -/
theorem compositeTarget108IV12cFromAssociatedFuture :
    featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) false ∧
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) (Sum.inl 8) true ∧
    compositeTarget108FutureSupport .farFuture ∧ ¬ compositeTarget108FutureSupport .essenceOnly ∧
    compositeTarget108EpisodeLaws.strongerAffect .now .essenceOnly ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (108 : Nat) := by
  let Q := compositeTarget108EpisodeLaws
  let v : EthicaClosed.ThroughIIIEmbodied.DatedEpisodeView
      (3 : Nat) (4 : Nat) (108 : Nat) false true (Sum.inl 8 : IdeaCoordinate) :=
    ⟨.present,false,rfl,False⟩
  let w : EthicaClosed.ThroughIIIEmbodied.DatedEpisodeView
      (3 : Nat) (4 : Nat) (108 : Nat) false true (Sum.inl 8 : IdeaCoordinate) :=
    ⟨.future,false,rfl,True⟩
  have pair : ∀ a c, Q.comparable a c := by
    intro a c
    exact ⟨⟨⟨⟨rfl,.inr rfl,rfl⟩,rfl⟩,⟨⟨rfl,.inr rfl,rfl⟩,rfl⟩⟩,⟨⟨rfl,.inr rfl,rfl⟩,rfl⟩⟩
  have support : compositeTarget108FutureSupport .farFuture :=
    ⟨.inr rfl,compositeActualDelayedTraceAndAssociation.2.2.2.2⟩
  have noSupport : ¬ compositeTarget108FutureSupport .essenceOnly := by
    rintro ⟨h,_⟩
    rcases h with near | far
    · cases near
    · cases far
  have absent := compositeActualDelayedTraceAndAssociation.2.2.1
  let knows := compositeModalViewpointLaws.knowsNotNow (3 : Nat) (108 : Nat) true
  have notNowFar : knows .farFuture := ⟨⟨rfl,.inr rfl,rfl⟩,CompositeViewpoint.noConfusion⟩
  have notNowEss : knows .essenceOnly := ⟨⟨rfl,.inr rfl,rfl⟩,CompositeViewpoint.noConfusion⟩
  refine ⟨compositeOperation108.represents,compositeOperation108.presented,support,noSupport,?_,absent⟩
  exact EthicaClosed.ThroughIIIEmbodied.EpisodeComparison.IV12cSelectedEpisode Q
    .now .nearFuture .farFuture .essenceOnly v w w rfl rfl rfl
    ⟨⟨rfl,.inr rfl,rfl⟩,rfl⟩ ⟨⟨rfl,.inr rfl,rfl⟩,rfl⟩ ⟨⟨rfl,.inr rfl,rfl⟩,rfl⟩
    (pair _ _) (pair _ _) (pair _ _)
    (compositePerspectiveComparison.imaginedAsNearer (3 : Nat) (108 : Nat) true) ⟨rfl,rfl⟩
    (compositePerspectiveComparison.nearOnSameSideLessExcluding (3 : Nat) (108 : Nat) true)
    knows compositeTarget108FutureSupport notNowFar notNowEss support noSupport
    (fun _ _ _ _ => by change (1 : Nat) < 3; decide) (fun h j => Nat.lt_trans j h) (fun h j => Nat.lt_trans j h)

/-- The past and future readings use the very same represented
operation. The remembered cue and the remembered object differ. -/
theorem compositeTarget108IV13UsesSameComparison :
    featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) false ∧
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) (Sum.inl 8) true ∧
    compositeImagination.remembersAt (3 : Nat) (108 : Nat) true ∧
    compositeTarget108EpisodeLaws.strongerAffect .rememberedPast .essenceOnly := by
  let Q := compositeTarget108EpisodeLaws
  let knows := compositeModalViewpointLaws.knowsNotNow (3 : Nat) (108 : Nat) true
  let support := fun v => v = CompositeViewpoint.rememberedPast ∧
    compositeImagination.remembersAt (3 : Nat) (108 : Nat) true
  have recalled := compositeActualDelayedTraceAndAssociation.2.2.2.2
  refine ⟨compositeOperation108.represents,compositeOperation108.presented,recalled,?_⟩
  refine EthicaClosed.ThroughIIIEmbodied.EpisodeComparison.IV12SelectedEpisode Q
    .rememberedPast .essenceOnly ?_ knows support ?_ ?_ ⟨rfl,recalled⟩ ?_ ?_
  · exact ⟨⟨⟨⟨rfl,.inr rfl,rfl⟩,rfl⟩,⟨⟨rfl,.inr rfl,rfl⟩,rfl⟩⟩,⟨⟨rfl,.inr rfl,rfl⟩,rfl⟩⟩
  · exact ⟨⟨rfl,.inr rfl,rfl⟩,CompositeViewpoint.noConfusion⟩
  · exact ⟨⟨rfl,.inr rfl,rfl⟩,CompositeViewpoint.noConfusion⟩
  · exact fun hit => CompositeViewpoint.noConfusion hit.1
  · intro _ _ _ _
    change (1 : Nat) < 2
    decide

/-- IV.8 appraises exactly the object whose image is compared, so
the old cross-object obstruction is gone. IV.15 still needs an
actual desire caused by the reflection, not merely an act. -/
theorem compositeIV16IV17AppraisedTarget108ButNoEvaluationDesire :
    let V := compositeScopedEthicalVocabulary True True
    let E := compositeScopedConsciousEvaluation True True
    V.Bad (3 : Nat) (108 : Nat) ∧
    E.concerns (3 : Nat) (108 : Nat) (4 : Nat) false ∧
    E.sadnessAs (3 : Nat) (4 : Nat) false (Sum.inl 8) ∧
    E.consciouslyUptakes (3 : Nat) (Sum.inl 8) (Sum.inl 219) ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inl 219) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 219) ∧
    compositeTarget108EpisodeLaws.strongerAffect .now .nearFuture ∧
    compositeTarget108EpisodeLaws.strongerAffect .now .essenceOnly ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 219) (106 : Nat) ∧
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    compositeAffectiveRecall.Desire (3 : Nat) (120 : Nat) true ∧
    ¬ (∃ d, compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 219) d ∧
      compositeAffectiveRecall.Desire (3 : Nat) d true) := by
  have bad := compositeActualIV08ScopedObstruction True True
  have judged := compositeIV14SameTruthAndEvaluationNeedNotRestrain
  have agency := compositeIV15TrueAdequateEvaluationDoesNotIdentifyDesire
  have comparison := compositeTarget108IV12cFromAssociatedFuture
  exact ⟨bad.2.1.mpr ⟨trivial,trivial⟩,judged.2.2.2.2.2.1,bad.2.2.1.mpr trivial,
    judged.2.1,judged.1,agency.2.1,
    (by change (8 : Nat) < 10; decide),comparison.2.2.2.2.1,
    agency.2.2.1,agency.2.2.2.1,compositeIV44DesireWithLoveNotAComparison.1,agency.2.2.2.2⟩

/-- All available actual desires at the comparison's time have
the one already registered bearer. In particular two different
actual desire episodes cannot be supplied by a ranking of images. -/
theorem compositeIV17SameImageRankingDoesNotGiveTwoActualDesires :
    compositeTarget108EpisodeLaws.strongerAffect .now .essenceOnly ∧
    (∀ d, compositeAffectiveRecall.Desire (3 : Nat) d true → d = (120 : Nat)) ∧
    ¬ ∃ a c : Nat, compositeAffectiveRecall.Desire (3 : Nat) a true ∧
      compositeAffectiveRecall.Desire (3 : Nat) c true ∧ a ≠ c := by
  have e : ∀ d, compositeAffectiveRecall.Desire (3 : Nat) d true → d = (120 : Nat) :=
    fun _ hit => hit.1.1
  refine ⟨compositeTarget108IV12cFromAssociatedFuture.2.2.2.2.1,e,?_⟩
  rintro ⟨a,c,ha,hc,different⟩
  exact different ((e a ha).trans (e c hc).symm)

/-- Every hypothesis of the fourth-part present-evaluation setting
can be instantiated for the very same compared image episode. This
does not provide the independent association between evaluation
and desire required further down the conditional proof. -/
def compositeIV16PresentDesireSettingForCompared108 :
    EthicaClosed.ThroughIIIEmbodied.PresentDesireSetting compositeEmbodied compositeScopedAgency
      (compositeScopedEthicalVocabulary True True) (compositeScopedConsciousEvaluation True True)
      (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) false := by
  have finite := taggedFinite 3 (by decide)
  have bad := compositeActualIV08ScopedObstruction True True
  have judged := compositeIV14SameTruthAndEvaluationNeedNotRestrain
  have agency := compositeIV15TrueAdequateEvaluationDoesNotIdentifyDesire
  refine ⟨rfl,finite,mixedGodAt (O := Bool),compositeOperation108.own,compositeOperation108.represents.2,
    judged.2.2.2.2.2.1,.inr (bad.2.1.mpr ⟨trivial,trivial⟩),finite,?_⟩
  intro i k rep target
  have ei : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  subst i
  have ek : k = (Sum.inl 219 : IdeaCoordinate) := existenceTag k 219 target
  subst k
  exact ⟨judged.1,compositeActualII22ProperReflection.2.1,agency.2.1⟩

/-- The original field can only be ruled out on this carrier if its
output predicate really denotes a III.9 desire. A free predicate
could instead label the act token and thereby evade this test. -/
theorem compositeIV15EvaluationBridgeCannotAgreeWithActualDesire
    (P : EthicaClosed.QualitativeExternalPower compositeThroughIIIAgency
      (compositeScopedEthicalVocabulary True True))
    (L : EthicaClosed.DependenceAtEffect compositeThroughIIIAgency)
    (B : EthicaClosed.PassionStrengthLaws compositeThroughIIIAgency compositeConstitutionalContext
      compositeAffectionLayer (compositeScopedEthicalVocabulary True True) P L)
    (D : EthicaClosed.CompetingDesireLaws compositeThroughIIIAgency compositeConstitutionalContext
      compositeAffectionLayer (compositeScopedEthicalVocabulary True True) P L B
      (compositeScopedConsciousEvaluation True True)) :
    ¬ (∀ d : Nat, D.fromConsciousEvaluation (3 : Nat) (108 : Nat) (4 : Nat) false
      (Sum.inl 8) (Sum.inl 219) d → compositeAffectiveRecall.Desire (3 : Nat) d true) := by
  intro faithful
  have aligned := compositeIV16IV17AppraisedTarget108ButNoEvaluationDesire
  have ready := compositeIV16PresentDesireSettingForCompared108
  have known := ready.knownOrigin (Sum.inl 8) (Sum.inl 219) compositeOperation108.represents rfl
  obtain ⟨d,desire,cause⟩ := D.evaluationYieldsDesireOfAdequateOrigin
    (3 : Nat) (108 : Nat) (4 : Nat) false (Sum.inl 8) (Sum.inl 219) ready.subject
    compositeOperation108.represents known.1 aligned.2.2.2.1 (.inr aligned.2.2.1) known.2.1 known.2.2
  exact compositeIV15TrueAdequateEvaluationDoesNotIdentifyDesire.2.2.2.2 ⟨d,cause,faithful d desire⟩

/-- A one-episode extension of practical content, not of agency,
causality or the original recall layer. The switch registers
avoidance of 108, not pursuit of the familiar target 120. -/
def compositeRealizedEvaluationAim (on : Bool) :
    EthicaClosed.ThroughIIIAgency.EvaluativeAimLayer compositeThroughIIIAgency where
  directs (h d e : Nat) (t : Bool) direction :=
    on = true ∧ h = 3 ∧ d = 106 ∧ e = 108 ∧ t = true ∧ direction = .avoid
  awareOfDirection (h d e : Nat) (t : Bool) direction :=
    on = true ∧ h = 3 ∧ d = 106 ∧ e = 108 ∧ t = true ∧ direction = .avoid ∧
      compositeAwareness.awareOfPersistence h

/-- The same act and same warranted evaluation occur in both
profiles. Only the profile with the explicit end realizes an
avoidance desire here; the old positive appraisal is unchanged. -/
theorem compositeIV15RegisteredAvoidanceKeepsActualAgency (on : Bool) :
    let U := compositeRealizedEvaluationAim on
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 219) (106 : Nat) ∧
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    compositeTarget108EpisodeLaws.strongerAffect .now .essenceOnly ∧
    compositeAppraisedFavorably (3 : Nat) (120 : Nat) false ∧
    compositePresentedPracticalAim.aimsToProduce (3 : Nat) (120 : Nat) false ∧
    (U.DesireAt (3 : Nat) (106 : Nat) (108 : Nat) true .avoid ↔ on = true) ∧
    ¬ U.DesireAt (3 : Nat) (106 : Nat) (108 : Nat) true .seek ∧
    ¬ U.DesireAt (3 : Nat) (106 : Nat) (120 : Nat) true .seek := by
  let U := compositeRealizedEvaluationAim on
  have aligned := compositeIV16IV17AppraisedTarget108ButNoEvaluationDesire
  have anchored := compositeIV16PresentDesireSettingForCompared108
  have appraised := compositeActualIV19FavorableAppraisalAndSameAim
  have awareness := compositeActualIII09EffortAcrossIdeaKinds.1
  have causal := compositeIV15TrueAdequateEvaluationDoesNotIdentifyDesire
  refine ⟨aligned.1,causal.2.2.1,causal.2.2.2.1,
    compositeTarget108IV12cFromAssociatedFuture.2.2.2.2.1,appraised.1,appraised.2.1,?_,?_,?_⟩
  · constructor
    · exact fun d => d.1.1
    · intro enabled
      have goal : U.DesireAt (3 : Nat) (106 : Nat) (108 : Nat) true .avoid :=
        ⟨⟨enabled,rfl,rfl,rfl,rfl,rfl⟩,⟨enabled,rfl,rfl,rfl,rfl,rfl,awareness⟩⟩
      have known := anchored.knownOrigin (Sum.inl 8) (Sum.inl 219) compositeOperation108.represents rfl
      exact (EthicaClosed.ThroughIIIAgency.IV15ActiveAvoidanceFromRegisteredAim compositeThroughIIIAgency
        (compositeScopedEthicalVocabulary True True) (compositeScopedConsciousEvaluation True True)
        U (3 : Nat) (4 : Nat) (108 : Nat) (106 : Nat) false true (Sum.inl 8) (Sum.inl 219)
        anchored.human anchored.finite anchored.subject compositeOperation108.represents aligned.1
        aligned.2.2.2.1 known.1 known.2.1 known.2.2 causal.2.2.1 goal).2.2.2.2.2.2.2.2
  · intro d
    cases d.1.2.2.2.2.2
  · intro d
    exact (by decide : (120 : Nat) ≠ 108) d.1.2.2.2.1

/-- The rendered outcome remains 120. Availability as a practical
result now is separate from the already verified earlier pursuit. -/
def compositeCurrentRemovalRenderingAim (available : Bool) :
    EthicaClosed.ThroughIIIEmbodied.PresentedPracticalAim compositeEmbodied compositeAffectionLayer
      compositePresentedPower compositePresentedEffort where
  sameResultAvailable (h z : Nat) (t : Bool) :=
    compositePresentedPracticalAim.sameResultAvailable h z t ∨
      (h = 3 ∧ z = 120 ∧ t = true ∧ available = true)
  aimsToProduce (h z : Nat) (t : Bool) :=
    compositePresentedPracticalAim.aimsToProduce h z t ∨
      (h = 3 ∧ z = 120 ∧ t = true ∧ available = true ∧ compositePresentedEffort.tendsTowardImage h z t)
  tendingTowardsAvailableResultSuppliesAim h z t attends possible := by
    rcases possible with old | new
    · exact .inl (compositePresentedPracticalAim.tendingTowardsAvailableResultSuppliesAim h z t attends old)
    · exact .inr ⟨new.1,new.2.1,new.2.2.1,new.2.2.2,attends⟩

def compositeRemovalOutcomeMeaning (meaning : Bool) (h z e : Nat) (t : Bool) : Prop :=
  h = 3 ∧ z = 120 ∧ e = 108 ∧ t = true ∧ meaning = true

def compositeCurrentRemovalMeaning (available meaning : Bool) :
    EthicaClosed.ThroughIIIEmbodied.PresentedRemovalMeaning compositeEmbodied compositeAffectionLayer
      compositePresentedPower compositePresentedEffort (compositeCurrentRemovalRenderingAim available) where
  removalOutcome := compositeRemovalOutcomeMeaning meaning
  aimsToRemove (h e : Nat) (t : Bool) := ∃ z : Nat, compositeRemovalOutcomeMeaning meaning h z e t ∧
    (compositeCurrentRemovalRenderingAim available).aimsToProduce h z t
  removalMeansTargetsSameObject _ z _ _ significance aim := ⟨z,significance,aim⟩

/-- The same negative evaluation and actual images leave open whether
the joyful rendering is an available way to remove this very object.
The two distinct operations are not determined by their common idea. -/
theorem compositeIV19AppraisedHarmAndAvoidanceAreSeparate (available meaning : Bool) :
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    compositeImaginesLoss (3 : Nat) (108 : Nat) true ∧
    compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) (51 : Nat) true ∧
    (compositePresentedPracticalAim.aimsToProduce (3 : Nat) (120 : Nat) false) ∧
    ((compositeCurrentRemovalMeaning available meaning).aimsToRemove (3 : Nat) (108 : Nat) true ↔
      available = true ∧ meaning = true) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (108 : Nat) := by
  have bad := (compositeActualIV08ScopedObstruction True True).2.1.mpr ⟨trivial,trivial⟩
  have affect := compositeActualIII19III20OneImageTwoResponseTokens
  have attribution := compositeActualV02DetachedAttentionKeepsJoy.1
  refine ⟨bad,affect.1,attribution,compositeActualIII28AimNotLaterExistence.1,?_,
    compositeActualDelayedTraceAndAssociation.2.2.1⟩
  constructor
  · rintro ⟨z,meaningful,prior | now⟩
    · exact (Bool.noConfusion prior.2.2.1)
    · exact ⟨now.2.2.2.1,meaningful.2.2.2.2⟩
  · intro enabled
    exact compositeEmbodied.III28PresentedRemove compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates
      (compositeCurrentRemovalRenderingAim available) (compositeCurrentRemovalMeaning available meaning)
      (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (51 : Nat) (120 : Nat) false true true rfl
      (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool)) compositeOperation108.own
      (compositeBodyAt 108 (by decide) rfl) (compositeBodyAt 120 (by decide) rfl)
      compositeOperation108.bodily (fun blocked => blocked) compositeOperation120.bodily (fun blocked => blocked)
      compositeActualIII17SameObjectOpposedOrientations.2.1 ⟨affect.1,rfl,affect.2.2.1.1⟩ attribution
      (.inr ⟨rfl,rfl,rfl,enabled.1⟩) ⟨rfl,rfl,rfl,rfl,enabled.2⟩

/-- Fix the result's availability and its significance for 108.
The model varies only whether the actual act takes that end and
whether its subject attends to that end in the very act. -/
def compositeAvoidanceUptake (aligned attended : Bool) :
    EthicaClosed.ThroughIIIAgency.EvaluativeAimUptake compositeThroughIIIAgency where
  aimsAtTarget (h e : Nat) (t : Bool) r :=
    (compositeCurrentRemovalMeaning true true).aimsToRemove h e t ∧ r = .avoid
  actTakesThatEnd (h d e : Nat) (t : Bool) r :=
    aligned = true ∧ h = 3 ∧ d = 106 ∧ e = 108 ∧ t = true ∧ r = .avoid
  awareOfEndOfAct (h d e : Nat) (t : Bool) r :=
    aligned = true ∧ attended = true ∧ h = 3 ∧ d = 106 ∧ e = 108 ∧ t = true ∧ r = .avoid ∧
      compositeAwareness.awareOfPersistence h

/-- The route from the image of removal anchors the target of the
aim. The reflection is the actual cause of the act, not the
rendering to which joy is attributed. Holding both fixed still
admits profiles without an act-level conscious desire. -/
theorem compositeIV15IV19SameAimDoesNotFixActSpecificConsciousDesire (aligned attended : Bool) :
    let U := compositeAvoidanceUptake aligned attended
    (compositeCurrentRemovalMeaning true true).aimsToRemove (3 : Nat) (108 : Nat) true ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 219) (106 : Nat) ∧
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) (51 : Nat) true ∧
    ¬ compositeAffectiveRecall.efficientSource (120 : Nat) (51 : Nat) ∧
    (U.toLayer.DesireAt (3 : Nat) (106 : Nat) (108 : Nat) true .avoid ↔
      aligned = true ∧ attended = true) := by
  let U := compositeAvoidanceUptake aligned attended
  have removal := compositeIV19AppraisedHarmAndAvoidanceAreSeparate true true
  have aim := removal.2.2.2.2.1.mpr ⟨rfl,rfl⟩
  have caused := compositeIV15TrueAdequateEvaluationDoesNotIdentifyDesire
  have aware := compositeActualIII09EffortAcrossIdeaKinds.1
  have setting := compositeIV16PresentDesireSettingForCompared108
  refine ⟨aim,caused.2.2.1,caused.2.2.2.1,removal.2.2.1,
    compositeActualIV19FavorableAppraisalAndSameAim.2.2.2.2,?_⟩
  rw [EthicaClosed.ThroughIIIAgency.evaluatedDesireIffAimAlignmentAwareness]
  constructor
  · exact fun given => ⟨given.2.1.1,given.2.2.2.1⟩
  · intro guard
    have licensed : U.toLayer.DesireAt (3 : Nat) (106 : Nat) (108 : Nat) true .avoid :=
      (EthicaClosed.ThroughIIIAgency.evaluatedDesireIffAimAlignmentAwareness U
        (3 : Nat) (106 : Nat) (108 : Nat) true .avoid).mpr
        ⟨⟨aim,rfl⟩,⟨guard.1,rfl,rfl,rfl,rfl,rfl⟩,⟨guard.1,guard.2,rfl,rfl,rfl,rfl,rfl,aware⟩⟩
    have known := setting.knownOrigin (Sum.inl 8) (Sum.inl 219) compositeOperation108.represents rfl
    have result := EthicaClosed.ThroughIIIAgency.IV15ActiveAvoidanceFromRegisteredAim
      compositeThroughIIIAgency (compositeScopedEthicalVocabulary True True)
      (compositeScopedConsciousEvaluation True True) U.toLayer
      (3 : Nat) (4 : Nat) (108 : Nat) (106 : Nat) false true (Sum.inl 8) (Sum.inl 219)
      setting.human setting.finite setting.subject compositeOperation108.represents removal.1
      compositeIV16IV17AppraisedTarget108ButNoEvaluationDesire.2.2.2.1
      known.1 known.2.1 known.2.2 caused.2.2.1 licensed
    exact (EthicaClosed.ThroughIIIAgency.evaluatedDesireIffAimAlignmentAwareness U
      (3 : Nat) (106 : Nat) (108 : Nat) true .avoid).mp result.2.2.2.2.2.2.2.2

/-- Rival() is a desire role, not the number 5 of its source
passion and not the number 51 of the joy attributed to a rendering. -/
def compositeSameCaseRival (registered opposed coupled : Bool) :
    EthicaClosed.ThroughIIIAgency.SameCaseDesireCompetition compositeThroughIIIAgency Unit where
  bornFrom w (h p : Nat) _ (t : Bool) :=
    w = featureConceptualEdgeBase.actualCase ∧ h = 3 ∧ p = 5 ∧ t = true ∧ registered = true
  rivalSeeks w (h : Nat) _ (e : Nat) (t : Bool) :=
    w = featureConceptualEdgeBase.actualCase ∧ h = 3 ∧ t = true ∧ registered = true ∧
      e = (if opposed then 108 else 120)
  intervenes w (h : Nat) _ (d : Nat) (t : Bool) :=
    w = featureConceptualEdgeBase.actualCase ∧ h = 3 ∧ d = 106 ∧ t = true ∧ coupled = true

/-- The same strong candidate is available numerically in all
profiles. It can fail to be a registered rival, target a different
thing, or fail to intervene. The finite pressure values only
witness the operational reading of a sufficient condition. -/
theorem compositeIV15OneStrongRivalNeedsSourceOppositionAndIntervention
    (registered opposed coupled : Bool) :
    let U := (compositeAvoidanceUptake true true).toLayer
    U.DesireAt (3 : Nat) (106 : Nat) (108 : Nat) true .avoid ∧
    compositeAffect.Suffers (3 : Nat) (5 : Nat) ∧
    (10 : Nat) < 12 ∧
    (EthicaClosed.ThroughIIIAgency.contestResidual 10 12 (registered && opposed && coupled) < 10 ↔
      registered = true ∧ opposed = true ∧ coupled = true) := by
  let U := (compositeAvoidanceUptake true true).toLayer
  have desire : U.DesireAt (3 : Nat) (106 : Nat) (108 : Nat) true .avoid :=
    (compositeIV15IV19SameAimDoesNotFixActSpecificConsciousDesire true true).2.2.2.2.2.mpr ⟨rfl,rfl⟩
  have suffers := compositeActualIII01III03ScopedOrigins.2.1
  refine ⟨desire,suffers,by decide,?_⟩
  constructor
  · intro drop
    have yes := ((EthicaClosed.ThroughIIIAgency.contestResidualDropsIff 10 12
      (registered && opposed && coupled) (by decide)).mp drop).1
    cases registered <;> cases opposed <;> cases coupled <;> simp_all
  · rintro ⟨rfl,rfl,rfl⟩
    have active := EthicaClosed.ThroughIIIAgency.IV15ScopedRivalReduction (compositeSameCaseRival true true true) U
      featureConceptualEdgeBase.actualCase (3 : Nat) (106 : Nat) (5 : Nat) (108 : Nat) () true
      featureExtendedI.property.b13ActualCaseAdmissible desire suffers
      ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩
      10 12 (by decide) (by decide)
    exact active.2.2.2.2.2.2

/-- An explicitly chosen transfer of the image-comparison order to
a desire-pressure scale. Viewpoints are not new actual desire
tokens: they parameterize the same case, subject, aim and rival. -/
def compositeViewDesireIntensity (view : CompositeViewpoint) : Nat :=
  2 * compositeViewRank view

def compositeSameRivalChecks (view : CompositeViewpoint) (pressure : Nat) : Prop :=
  EthicaClosed.ThroughIIIAgency.contestResidual (compositeViewDesireIntensity view) pressure true <
    compositeViewDesireIntensity view

theorem compositeIV16IV17LowerThresholdSameRival :
    let U := (compositeAvoidanceUptake true true).toLayer
    let C := compositeSameCaseRival true true true
    let w := featureConceptualEdgeBase.actualCase
    U.DesireAt (3 : Nat) (106 : Nat) (108 : Nat) true .avoid ∧
    compositeAffect.Suffers (3 : Nat) (5 : Nat) ∧
    C.bornFrom w (3 : Nat) (5 : Nat) () true ∧
    C.rivalSeeks w (3 : Nat) () (108 : Nat) true ∧
    C.intervenes w (3 : Nat) () (106 : Nat) true ∧
    (∀ p, compositeSameRivalChecks .now p →
      compositeSameRivalChecks .nearFuture p ∧ compositeSameRivalChecks .essenceOnly p) ∧
    (compositeSameRivalChecks .nearFuture 9 ∧ compositeSameRivalChecks .essenceOnly 9 ∧
      ¬ compositeSameRivalChecks .now 9) ∧
    (compositeSameRivalChecks .now 12 ∧ compositeSameRivalChecks .nearFuture 12 ∧
      compositeSameRivalChecks .essenceOnly 12) := by
  have source := compositeIV15OneStrongRivalNeedsSourceOppositionAndIntervention true true true
  have comparisons := compositeIV16IV17AppraisedTarget108ButNoEvaluationDesire
  have nearOrder : compositeViewDesireIntensity .nearFuture < compositeViewDesireIntensity .now :=
    comparisons.2.2.2.2.2.2.1
  have contingencyOrder : compositeViewDesireIntensity .essenceOnly < compositeViewDesireIntensity .now :=
    comparisons.2.2.2.2.2.2.2.1
  have near : 0 < compositeViewDesireIntensity .nearFuture := by decide
  have essence : 0 < compositeViewDesireIntensity .essenceOnly := by decide
  have byNow : ∀ p, compositeSameRivalChecks .now p →
      compositeSameRivalChecks .nearFuture p ∧ compositeSameRivalChecks .essenceOnly p :=
    fun p press =>
    ⟨(EthicaClosed.ThroughIIIAgency.sameRivalLowerThreshold _ _ near nearOrder).1 p press,
      (EthicaClosed.ThroughIIIAgency.sameRivalLowerThreshold _ _ essence contingencyOrder).1 p press⟩
  have now12 : compositeSameRivalChecks .now 12 := source.2.2.2.mpr ⟨rfl,rfl,rfl⟩
  exact ⟨source.1,source.2.1,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,
    byNow,⟨(by change (0 : Nat) < 8; decide),(by change (0 : Nat) < 2; decide),
      (by change ¬ (10 : Nat) < 10; decide)⟩,now12,byNow 12 now12⟩

/-- In the original attribution profile every registered efficient
source ends at a neutral or sad token, never at a joy token. -/
theorem compositeIV18NoJoyWithRegisteredEfficientSource :
    ¬ ∃ e x : Nat, compositeAffectiveRecall.efficientSource e x ∧
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (3 : Nat) x true .joy := by
  rintro ⟨e,x,source,joy⟩
  rcases source with cue | grief
  · have eq := cue.2
    subst x
    exact EthicaClosed.ThroughIIIEmbodied.Direction.noConfusion joy.2
  · have eq := grief.2
    subst x
    exact EthicaClosed.ThroughIIIEmbodied.Direction.noConfusion joy.2

/-- An alternative explicit contribution, not a reclassification in
the original neutral-cue profile. The old neutral-cue lemma remains
available only where this new profile still has a neutral cue. -/
def compositeIV18Contribution (positive : Bool) (h y : Nat) (t : Bool) :
    EthicaClosed.ThroughIIIEmbodied.Direction :=
  if positive = true ∧ h = 3 ∧ y = 50 ∧ t = true then .joy else compositeContribution h y t

def compositeIV18Attribution (positive : Bool) :
    EthicaClosed.ThroughIIIEmbodied.AffectAttribution compositeEmbodied compositeAffectionLayer compositeAffectiveRecall :=
  { compositeAttribution with
    contribution := compositeIV18Contribution positive
    b15Accidental := by
      intro h b e d x y u t o p previousCue previousTarget clue yCue recall source neutral current ySeen indirect
      change compositeIV18Contribution positive h x t = .neutral at neutral
      by_cases marked : positive = true ∧ h = (3 : Nat) ∧ x = (50 : Nat) ∧ t = true
      · exact (EthicaClosed.ThroughIIIEmbodied.Direction.noConfusion
          (by simpa only [compositeIV18Contribution,if_pos marked] using neutral : EthicaClosed.ThroughIIIEmbodied.Direction.joy =
            .neutral))
      · exact compositeAttribution.b15Accidental h b e d x y u t o p previousCue previousTarget clue yCue recall
          source (by simpa only [compositeIV18Contribution,if_neg marked] using neutral) current ySeen indirect }

def compositeIV18Force (u : Nat) : Nat := if u = 120 then 3 else if u = 106 then 2 else 1

/-- Issuance and common basis are explicit registrations. The
numbers order the illustrative positive and negative desires; they
are not an interpretation of the magnitude of all joy or sadness. -/
def compositeIV18ValenceRules (positive : Bool) :
    EthicaClosed.ThroughIIIEmbodied.DesireByValenceLaws compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall (compositeIV18Attribution positive) where
  issuedFrom (h u x : Nat) (t : Bool) := h = 3 ∧ t = true ∧
    ((u = 120 ∧ x = 50) ∨ (u = 108 ∧ x = 52))
  sharesBasis (h u v z : Nat) (t : Bool) := h = 3 ∧ u = 120 ∧ v = 108 ∧ z = 106 ∧ t = true
  atMostForce _ _ (v z : Nat) := compositeIV18Force v ≤ compositeIV18Force z
  strictlyBelowForce _ _ (v z : Nat) := compositeIV18Force v < compositeIV18Force z
  jointlySupported (h : Nat) (t : Bool) (u c z : Nat) :=
    h = 3 ∧ t = true ∧ u = 120 ∧ c = 120 ∧ compositeConatus.effectOfPersistence h z
  checkedBySadness (h : Nat) (t : Bool) (v y : Nat) := h = 3 ∧ t = true ∧ v = 108 ∧ y = 52
  sharedDesireBasisExpressesEssence := by
    intro h u v z x y t _ _ profile
    rw [profile.1,profile.2.2.2.1]
    exact compositeActual106Persists.2
  joyfulContributionStrictlySupports := by
    intro h u x c z t issued joy source external persistence
    rcases issued.2.2 with left | right
    · obtain ⟨rfl,rfl⟩ := left
      have c120 : c = (120 : Nat) := source.elim And.left (fun bad => (by decide : (50 : Nat) ≠ 52) bad.2 |>.elim)
      have below : compositeIV18Force z < compositeIV18Force 120 := by
        have ne : (show Nat from z) ≠ 120 := by
          intro eq
          have ez : z = (120 : Nat) := eq
          have eh : h = (3 : Nat) := issued.1
          subst z
          subst h
          rcases persistence.2 with root | finite
          · exact (by decide : (3 : Nat) ≠ 0) root.1
          · rcases finite.2 with prior | next
            · rcases prior with step | special
              · exact (by decide : (120 : Nat) ≠ 4) step.2
              · exact (by decide : (120 : Nat) ≠ 106) special.2
            · exact (by decide : (120 : Nat) ≠ 7) next.2
        change (if (show Nat from z) = 120 then 3 else if (show Nat from z) = 106 then 2 else 1) < (3 : Nat)
        rw [if_neg ne]
        split <;> decide
      exact ⟨⟨issued.1,issued.2.1,rfl,c120,persistence⟩,below⟩
    · obtain ⟨_,rfl⟩ := right
      have pos : ¬ (positive = true ∧ h = (3 : Nat) ∧ (52 : Nat) = 50 ∧ t = true) :=
        fun bad => (by decide : (52 : Nat) ≠ 50) bad.2.2.1
      have contribution := joy.2
      have clash : EthicaClosed.ThroughIIIEmbodied.Direction.sadness = .joy := by
        change compositeIV18Contribution positive h (52 : Nat) t = .joy at contribution
        simpa only [compositeIV18Contribution,if_neg pos] using contribution
      exact EthicaClosed.ThroughIIIEmbodied.Direction.noConfusion clash
  sadnessLimitsTheComparedDesire := by
    intro h v y z t issued sad persistence
    rcases issued.2.2 with left | right
    · obtain ⟨rfl,rfl⟩ := left
      have ns : ¬ EthicaClosed.ThroughIIIEmbodied.Direction.joy = .sadness :=
        EthicaClosed.ThroughIIIEmbodied.Direction.noConfusion
      have nn : ¬ EthicaClosed.ThroughIIIEmbodied.Direction.neutral = .sadness :=
        EthicaClosed.ThroughIIIEmbodied.Direction.noConfusion
      have checked := sad.2
      change compositeIV18Contribution positive h (50 : Nat) t = .sadness at checked
      unfold compositeIV18Contribution at checked
      split at checked
      · exact (ns checked).elim
      · exact (nn checked).elim
    · obtain ⟨rfl,rfl⟩ := right
      refine ⟨⟨issued.1,issued.2.1,rfl,rfl⟩,?_⟩
      change (1 : Nat) ≤ compositeIV18Force z
      unfold compositeIV18Force
      split <;> first | decide | (split <;> decide)
  weakThenStrictComparison _ _ _ _ _ le lt := Nat.lt_of_le_of_lt le lt

theorem compositeIV18AlternativeJoyAndSadnessShareBasis :
    let L := compositeIV18ValenceRules true
    compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    L.jointlySupported (3 : Nat) true (120 : Nat) (120 : Nat) (106 : Nat) ∧
    L.checkedBySadness (3 : Nat) true (108 : Nat) (52 : Nat) ∧
    L.strictlyBelowForce (3 : Nat) true (108 : Nat) (120 : Nat) :=
  compositeEmbodied.IV18 compositeAffectionLayer compositeAffectiveRecall (compositeIV18Attribution true)
    (compositeIV18ValenceRules true) (3 : Nat) (120 : Nat) (108 : Nat) (106 : Nat) (50 : Nat) (52 : Nat) (120 : Nat)
    true (taggedFinite 3 (by decide)) ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩ ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩
    ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨⟨rfl,.inl rfl⟩,rfl⟩ ⟨⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,rfl⟩
    (.inl ⟨rfl,rfl⟩) (by change (120 : Nat) ≠ 3; decide)

/-- The capacity ranking is a chosen rank, not a comparison of
the persons' dignity. Both finite people instantiate the same
desire, persistence and utility rules on their own active effects. -/
theorem dualGuardedIV20ToIV22cBothActualActors (enabled : Prop) (access : enabled) :
    let K := dualGuardedPractical enabled
    let C := dualEssenceConatus enabled
    K.virtueDegree (3 : Nat) < K.virtueDegree (107 : Nat) ∧
    K.desiresLivingWell (3 : Nat) ∧ K.desiresActualLife (3 : Nat) ∧
    K.desiresLivingWell (107 : Nat) ∧ K.desiresActualLife (107 : Nat) ∧
    K.properUtilityBasis (3 : Nat) (106 : Nat) ∧
    K.properUtilityBasis (107 : Nat) (111 : Nat) ∧
    (∀ p : Nat, C.effectOfPersistence (3 : Nat) p → ¬ K.priorInConception (3 : Nat) (106 : Nat) p) ∧
    (∀ p : Nat, C.effectOfPersistence (107 : Nat) p → ¬ K.priorInConception (107 : Nat) (111 : Nat) p) := by
  let F := (dualGuardedThroughIV enabled).toThroughIVVirtue
  let K := dualGuardedPractical enabled
  have f3 := taggedFinite 3 (by decide)
  have f107 := taggedFinite 107 (by decide)
  have seen3 : (dualEssenceVocabulary enabled).perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    .inl (.inl (.inl (.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩)))
  have virtue3 := ((dualGuardedThroughIV enabled).IV23 (3 : Nat) (106 : Nat) (Sum.inr 4)
    (.inl rfl) trivial seen3 dualIII01FirstActionAndPassionWithSecondAction.1).2 compositeCommonSeedAdequate
  have seen107 := (dualOwnEssenceAccessIffGuard enabled).mpr access
  have adequately107 := (compositeAdequacyIffNotFragmentary (Sum.inr 112)).mpr (by simp [compositeFragmentaryInput])
  have origin107 := (dualGuardedOwnEssenceWithSameActualOperation enabled access).2.2.1
  have virtue107 := ((dualGuardedThroughIV enabled).IV23 (107 : Nat) (111 : Nat) (Sum.inr 112)
    (.inr rfl) trivial seen107 origin107).2 adequately107
  have effort := dualRetainsII40AndSharedIII07
  have desire3 : K.desiresLivingWell (3 : Nat) :=
    ⟨.inl rfl,(106 : Nat),dualIII01FirstActionAndPassionWithSecondAction.2.1⟩
  have desire107 : K.desiresLivingWell (107 : Nat) :=
    ⟨.inr rfl,(111 : Nat),(dualGuardedOwnEssenceWithSameActualOperation enabled access).2.2.2.1⟩
  have basis3 := F.IV22c (3 : Nat) (106 : Nat) (106 : Nat) f3 virtue3 effort.2.2.1
  have basis107 := F.IV22c (107 : Nat) (111 : Nat) (111 : Nat) f107 virtue107 effort.2.2.2
  exact ⟨(F.IV20 (3 : Nat) (107 : Nat) f3).2.1 (by change occurrenceRank 3 < occurrenceRank 107; decide),
    desire3,F.IV21 (3 : Nat) f3 desire3,desire107,F.IV21 (107 : Nat) f107 desire107,
    basis3.2,basis107.2,fun p hp => F.IV22 (3 : Nat) (106 : Nat) p f3 virtue3 hp,
    fun p hp => F.IV22 (107 : Nat) (111 : Nat) p f107 virtue107 hp⟩

/-- In the same guarded carrier, an own-nature effect can satisfy the
practical proxy without an idea-origin witness for that very effect. -/
theorem dualGuardedIV24PracticalProxyDoesNotSupplyIdeaOrigin (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    let K := dualGuardedPractical enabled
    F.V.evaluation.VirtuousPower (3 : Nat) (7 : Nat) ∧
    K.reasonDirects (3 : Nat) (7 : Nat) ∧
    K.properUtilityBasis (3 : Nat) (7 : Nat) ∧
    (∀ i : IdeaCoordinate, ¬ F.agency.causedThroughIdea (3 : Nat) i (7 : Nat)) ∧
    GuardedReasonAt enabled 3 106 (Sum.inr 4) ∧
    K.properUtilityBasis (3 : Nat) (106 : Nat) := by
  let F := dualGuardedThroughIV enabled
  have finite := taggedFinite 3 (by decide)
  have human : (dualEssenceVocabulary enabled).human (3 : Nat) := .inl rfl
  have own : featureConceptualEdgeBase.EffectFollowsFromNature (3 : Nat) (7 : Nat) :=
    .inr ⟨rfl,.inr ⟨by decide,rfl⟩⟩
  have virtue : F.V.evaluation.VirtuousPower (3 : Nat) (7 : Nat) := ⟨human,own,own⟩
  have practical := (F.V.IV24 (3 : Nat) (7 : Nat) finite human).mp virtue
  have noOrigin (i : IdeaCoordinate) :
      ¬ F.agency.causedThroughIdea (3 : Nat) i (7 : Nat) := by
    rintro ⟨_,_,realized⟩
    rcases realized with ⟨_,_,(good | bad)⟩ | ⟨other,_,_,_⟩
    · exact (by decide : (7 : Nat) ≠ 106) good.2
    · exact (by decide : (7 : Nat) ≠ 5) bad.2
    · exact (by decide : (3 : Nat) ≠ 107) other
  have seen : (dualEssenceVocabulary enabled).perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    .inl (.inl (.inl (.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩)))
  have origin : F.agency.causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) :=
    dualIII01FirstActionAndPassionWithSecondAction.1
  have exactResult := (F.IV24FromIdea (3 : Nat) (106 : Nat) (Sum.inr 4)
    human finite seen origin).mp compositeCommonSeedAdequate
  exact ⟨virtue,practical.1,practical.2.2.2,noOrigin,
    ⟨human,seen,compositeCommonSeedAdequate,origin⟩,exactResult.2.2.2⟩

theorem dualGuardedIV26SharesActualPremiseNotEveryVirtuousEffect (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    F.RationalOriginFor (3 : Nat) (106 : Nat) ∧
    ¬ F.RationalOriginFor (3 : Nat) (7 : Nat) ∧
    F.V.effort.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    F.N.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) ∧
    F.N.AdequateIdea (Sum.inr 6) := by
  let F := dualGuardedThroughIV enabled
  let C := dualEssenceThroughII13 enabled
  let K : F.asAgency.ConstitutionalContext := ⟨C.finiteIdeas,C.occurrences,C.bodilyComposition⟩
  have human : F.N.human (3 : Nat) := .inl rfl
  have finite := taggedFinite 3 (by decide)
  have previous := dualGuardedIV24PracticalProxyDoesNotSupplyIdeaOrigin enabled
  have act := previous.2.2.2.2.1
  have split := F.IV24OriginSplit (3 : Nat) (106 : Nat) human finite.1
  have virtue := (F.IV23 (3 : Nat) (106 : Nat) (Sum.inr 4) human finite.1 act.2.1 act.2.2.2).2 act.2.2.1
  have derive := F.IV26FromRegisteredPremises K (dualGuardedRetainedDerivation enabled)
    (3 : Nat) (106 : Nat) [Sum.inr 4] (Sum.inr 4) (Sum.inr 6) human finite (by simp)
    act.2.2.2 compositeActualII40AndIII01Scope.1
    (fun i mem => (List.mem_singleton.mp mem).symm ▸ ⟨act.2.1,act.2.2.1⟩)
  exact ⟨split.mpr ⟨virtue,Sum.inr 4,act.2.1,act.2.2.2⟩,
    fun ⟨i,_,cause,_⟩ => previous.2.2.2.1 i cause,derive⟩

/-- The same active source and derivation are retained for all
obstruction/warrant settings. Neither shifts the evaluation to an
external means nor deletes the already accessible derivation. -/
theorem compositeIV27KeepsDerivedIdeaAndExactTarget (block warrant : Prop) :
    let U := compositeUnderstanding block warrant
    compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    U.understandsIn (3 : Nat) (Sum.inr 6) ∧
    U.contributesToUnderstanding (3 : Nat) (4 : Nat) ∧
    U.externalMeans (3 : Nat) (120 : Nat) ∧
    (∀ x : Nat, U.evaluatesTarget (3 : Nat) (Sum.inr 6) x ↔ x = 4) ∧
    (∀ x : Nat, U.impedesUnderstanding (3 : Nat) x ↔ x = 108 ∧ block ∧ warrant) := by
  let F := compositeAgencyWithEvaluation block warrant
  let U := compositeUnderstanding block warrant
  let K : F.asAgency.ConstitutionalContext := ⟨compositeC.finiteIdeas,compositeC.occurrences,compositeC.bodilyComposition⟩
  have seen := compositeActualII45ToII47DivineAspect.2.2.2.1
  have exactTarget : U.evaluatesTarget (3 : Nat) (Sum.inr 6) (4 : Nat) := ⟨rfl,rfl,rfl⟩
  have route := F.IV27AtDerivedTarget K compositeActualDerivation U (3 : Nat) (106 : Nat)
    (4 : Nat) [Sum.inr 4] (Sum.inr 4) (Sum.inr 6) rfl (taggedFinite 3 (by decide))
    (by simp) compositeCommonInputRealizesAction compositeActualII40AndIII01Scope.1
    (fun i mem => (List.mem_singleton.mp mem).symm ▸ ⟨seen,compositeCommonSeedAdequate⟩)
    compositeActualOwnBodyHelpful exactTarget
  refine ⟨route.1,route.2.1,route.2.2.1,⟨rfl,rfl,compositeOperation120.bodily.1⟩,?_,?_⟩
  · intro x
    exact ⟨fun w => w.2.2,fun eq => ⟨rfl,rfl,eq⟩⟩
  · intro x
    refine ⟨fun imp => ⟨imp.1.2.1,imp.2⟩,?_⟩
    rintro ⟨eq,b,w⟩
    exact route.2.2.2 x ⟨⟨rfl,eq,rfl⟩,b⟩ ⟨⟨rfl,eq,rfl⟩,b,w⟩

/-- Changing only the comparison leaves both adequate ideas and
their dependence facts fixed. Equality is a reflexive, transitive
comparison but provides no greatest member of this two-token
subdomain (nor of the whole domain containing them). -/
theorem dualGuardedIV28DependenceAndAccessDoNotFixOrdering (enabled : Prop) :
    let F := dualEssenceThroughII13 enabled
    let godIdea : IdeaCoordinate := Sum.inl 0
    let finiteIdea : IdeaCoordinate := Sum.inr 4
    F.M.ideatum godIdea = .existence (0 : Nat) ∧
    F.M.ideatum finiteIdea = .essence (4 : Nat) ∧
    F.M.ConceivedThroughGod (0 : Nat) (0 : Nat) ∧
    F.M.ConceivedThroughGod (0 : Nat) (4 : Nat) ∧
    F.cognitiveCandidate (3 : Nat) godIdea ∧ F.cognitiveCandidate (3 : Nat) finiteIdea ∧
    (∀ q, F.cognitiveCandidate (3 : Nat) q → F.cognitiveAtMost q godIdea) ∧
    (¬ ∃ j, F.cognitiveCandidate (3 : Nat) j ∧
      (∀ q, F.cognitiveCandidate (3 : Nat) q → q = j)) ∧
    ¬ (dualGuardedEvaluation enabled).Good (3 : Nat) (F.N.ideaMode godIdea) := by
  let F := dualEssenceThroughII13 enabled
  have best := dualGuardedIV36SharedCognitiveMaximumOnSameScope enabled (3 : Nat) (.inl rfl)
  have finite := (dualGuardedIV36SameMaximumDespiteDifferentAvailableIdeas enabled).1
  obtain ⟨g,there,_,holds,_⟩ := EthicaPartI.Extended.I15 featureExtendedI
  have same : g = (0 : Nat) := there.1.1
  subst g
  refine ⟨rfl,rfl,(holds (0 : Nat) trivial).2,(holds (4 : Nat) trivial).2,best.1,finite,best.2,?_,?_⟩
  · rintro ⟨j,_,highest⟩
    have a := highest (Sum.inl 0) best.1
    have b := highest (Sum.inr 4) finite
    exact Sum.noConfusion (a.trans b.symm)
  · intro good
    exact compositeIV28DependenceWithoutGoodOfGodTaggedIdea.2.2 ⟨Sum.inl 0,rfl,good⟩

/-- The incoming IV.28 field is false on the guarded carrier, even
with an arbitrary interpretation of the target-of-good relation. -/
theorem dualGuardedIV28DivineKnowledgeFieldFalse (enabled : Prop)
    (target : Nat → Nat → Nat → Prop) :
    let F := dualGuardedThroughIV enabled
    ¬ (∀ h g, F.N.human h → F.M.FiniteDeterminate h → F.M.God g →
      ∃ i, F.M.ideatum i = .existence g ∧ F.N.perceivesOccurrenceIdea h i ∧ F.N.AdequateIdea i ∧
        F.V.evaluation.Good h (F.N.ideaMode i) ∧ target h (F.N.ideaMode i) g) := by
  intro F field
  obtain ⟨i,tag,_,_,good,_⟩ := field (3 : Nat) (0 : Nat)
    (.inl rfl) (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool))
  have exactTag := existenceTag i 0 tag
  subst i
  exact (dualGuardedIV28DependenceAndAccessDoNotFixOrdering enabled).2.2.2.2.2.2.2.2 good

theorem dualGuardedIV28HighestCognitionContextImpossible (enabled : Prop)
    (U : EthicaPartIV.Understanding (dualGuardedThroughIV enabled).V.evaluation
      (dualGuardedThroughIV enabled).V.effort (dualGuardedThroughIV enabled).V.practical) :
    ¬ Nonempty (EthicaClosed.ThroughIVAgency.HighestCognitionLaws (dualGuardedThroughIV enabled) U) := by
  rintro ⟨L⟩
  exact dualGuardedIV28DivineKnowledgeFieldFalse enabled L.cognitiveTargetOfGood L.divineKnowledgeHere

/-- The God-existence idea is a greatest cognitive candidate for
both subjects and is the actual idea-origin of a distinct virtuous
effect in each. The original practical Good is left unchanged. -/
theorem dualGuardedIV28ScopedGreatestIdeaTwoVirtuousEffects (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    let S := dualEssenceThroughII13 enabled
    let i : IdeaCoordinate := Sum.inl 0
    (∀ h : Nat, dualPerson h → S.cognitiveCandidate h i ∧
      ∀ q, S.cognitiveCandidate h q → S.cognitiveAtMost q i) ∧
    F.agency.causedThroughIdea (3 : Nat) i (106 : Nat) ∧
    F.agency.causedThroughIdea (107 : Nat) i (111 : Nat) ∧
    F.V.evaluation.VirtuousPower (3 : Nat) (106 : Nat) ∧
    F.V.evaluation.VirtuousPower (107 : Nat) (111 : Nat) ∧
    (106 : Nat) ≠ 111 ∧
    ¬ F.V.evaluation.Good (3 : Nat) (F.N.ideaMode i) := by
  let F := dualGuardedThroughIV enabled
  let S := dualEssenceThroughII13 enabled
  let K : F.asAgency.ConstitutionalContext := ⟨S.finiteIdeas,S.occurrences,S.bodilyComposition⟩
  obtain ⟨i,tag,top⟩ := F.IV28ScopedCognitiveAndAct K (dualGuardedEssenceInvolvement enabled)
    (dualScopedEncounterContent enabled) (dualScopedDivineFeatures enabled)
    (dualGuardedHighestGoodAccess enabled) (0 : Nat) (mixedGodAt (O := Bool))
  have eq := existenceTag i 0 tag
  subst i
  have a := top (3 : Nat) (.inl rfl) (taggedFinite 3 (by decide))
  have b := top (107 : Nat) (.inr rfl) (taggedFinite 107 (by decide))
  obtain ⟨e,ea,ev⟩ := a.2.2
  obtain ⟨f,fa,fv⟩ := b.2.2
  have e106 : e = (106 : Nat) := by
    obtain ⟨_,_,got⟩ := ea
    rcases got with ⟨_,_,(right | wrong)⟩ | ⟨other,_,_,_⟩
    · exact right.2
    · exact ((compositeAdequacyIffNotFragmentary _).mp a.1.2.2 wrong.1).elim
    · exact ((by decide : (3 : Nat) ≠ 107) other).elim
  have f111 : f = (111 : Nat) := by
    obtain ⟨_,_,got⟩ := fa
    rcases got with ⟨other,_,_⟩ | ⟨_,_,_,right⟩
    · exact ((by decide : (107 : Nat) ≠ 3) other).elim
    · exact right
  subst e; subst f
  refine ⟨fun h who => ?_,ea,fa,ev,fv,by decide,
    (dualGuardedIV28DependenceAndAccessDoNotFixOrdering enabled).2.2.2.2.2.2.2.2⟩
  have finite : F.M.FiniteDeterminate h := by
    rcases who with rfl | rfl
    · exact taggedFinite 3 (by decide)
    · exact taggedFinite 107 (by decide)
  have witness := top h who finite
  exact ⟨witness.1,witness.2.1⟩

/-- The missing practical good is not repaired by moving the
    predicate from the idea-mode to God itself. Nonetheless the same
    adequate candidate realizes a virtuous act of intrinsic effort. -/
theorem dualGuardedIV28BothGoodReadingsFailButIntrinsicEffortHolds (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    let i : IdeaCoordinate := Sum.inl 0
    (¬ F.V.evaluation.Good (3 : Nat) (0 : Nat)) ∧
    (¬ F.V.evaluation.Good (3 : Nat) (F.N.ideaMode i)) ∧
    F.agency.causedThroughIdea (3 : Nat) i (106 : Nat) ∧
    F.V.effort.effectOfPersistence (3 : Nat) (106 : Nat) := by
  let F := dualGuardedThroughIV enabled
  let S := dualEssenceThroughII13 enabled
  let K : F.asAgency.ConstitutionalContext := ⟨S.finiteIdeas,S.occurrences,S.bodilyComposition⟩
  obtain ⟨j,tag,each⟩ := F.IV28ScopedCognitiveActAndIntrinsicEffort K
    (dualGuardedEssenceInvolvement enabled) (dualScopedEncounterContent enabled)
    (dualScopedDivineFeatures enabled) (dualGuardedHighestGoodAccess enabled)
    (0 : Nat) (mixedGodAt (O := Bool))
  have actualTag := existenceTag j 0 tag
  subst j
  obtain ⟨access,_,e,cause,_,effort⟩ := each (3 : Nat) (.inl rfl) (taggedFinite 3 (by decide))
  have e106 : e = (106 : Nat) := by
    obtain ⟨_,_,got⟩ := cause
    rcases got with ⟨_,_,(right | wrong)⟩ | ⟨other,_,_,_⟩
    · exact right.2
    · exact ((compositeAdequacyIffNotFragmentary _).mp access.2.2 wrong.1).elim
    · exact ((by decide : (3 : Nat) ≠ 107) other).elim
  subst e
  refine ⟨?_,(dualGuardedIV28ScopedGreatestIdeaTwoVirtuousEffects enabled).2.2.2.2.2.2,cause,effort⟩
  intro good
  have absurd : (0 : Nat) = 4 := good.1.1.2
  exact (by decide : (0 : Nat) ≠ 4) absurd

/-- The guarded extension preserves these already registered
    epistemic paths. It adds no equivalence of idea tokens. -/
def dualGuardedV25Routes (enabled : Prop) : KnowledgeRoutes (dualEssenceVocabulary enabled) where
  learnedFromFragmentarySensation := compositeJoinedKnowledgeRoutes.learnedFromFragmentarySensation
  learnedFromSigns := compositeJoinedKnowledgeRoutes.learnedFromSigns
  learnedFromCommonNotions := compositeJoinedKnowledgeRoutes.learnedFromCommonNotions
  proceedsFromAdequateAttributeEssence := compositeJoinedKnowledgeRoutes.proceedsFromAdequateAttributeEssence
  distinguishesBy := compositeJoinedKnowledgeRoutes.distinguishesBy

theorem dualGuardedV25ThirdKindEffortDoesNotIdentifyRankedIdeaAndSeed (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    let D := dualGuardedRetainedDerivation enabled
    let S := dualEssenceThroughII13 enabled
    S.cognitiveGreatest (3 : Nat) (Sum.inl 0) ∧
    F.agency.causedThroughIdea (3 : Nat) (Sum.inl 0) (106 : Nat) ∧
    IsKind F.N (dualGuardedV25Routes enabled) (3 : Nat) (Sum.inr 6) .third ∧
    F.agency.causedThroughIdea (3 : Nat) (Sum.inr 6) (106 : Nat) ∧
    F.V.effort.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    D.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
    ¬ D.followsInMind [Sum.inl 0] (Sum.inr 6) (3 : Nat) := by
  let F := dualGuardedThroughIV enabled
  let D := dualGuardedRetainedDerivation enabled
  let S := dualEssenceThroughII13 enabled
  let A : F.asAgency.ConstitutionalContext := ⟨S.finiteIdeas,S.occurrences,S.bodilyComposition⟩
  have actual := dualGuardedIV28ScopedGreatestIdeaTwoVirtuousEffects enabled
  have step : D.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) :=
    compositeActualII40AndIII01Scope.1
  have third : IsKind F.N (dualGuardedV25Routes enabled) (3 : Nat) (Sum.inr 6) .third :=
    compositeActualV28OneRationalSeedAndOneIntuitiveConclusion.2.1.2
  have seen : F.N.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    .inl (.inl (.inl (.inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩)))
  obtain ⟨_,adequate,e,source,_,effort⟩ :=
    F.V25EffortFromActuallyDerivedThirdKind (dualGuardedV25Routes enabled) A D (3 : Nat)
      [Sum.inr 4] (Sum.inr 6) (.inl rfl) (taggedFinite 3 (by decide)) third step
      (fun i mem => (List.mem_singleton.mp mem).symm ▸ ⟨seen,compositeCommonSeedAdequate⟩)
  have e106 : e = (106 : Nat) := by
    obtain ⟨_,_,got⟩ := source
    rcases got with ⟨_,_,(right | wrong)⟩ | ⟨other,_,_,_⟩
    · exact right.2
    · exact ((compositeAdequacyIffNotFragmentary _).mp adequate wrong.1).elim
    · exact ((by decide : (3 : Nat) ≠ 107) other).elim
  subst e
  exact ⟨actual.1 (3 : Nat) (.inl rfl),actual.2.1,third,source,effort,step,
    fun bad => (by decide : ([(Sum.inl 0 : IdeaCoordinate)] : List IdeaCoordinate) ≠ [Sum.inr 4]) bad.1⟩

/-- The indexed usefulness package cannot accompany an Agreement
on this very record. This does not refute each field independently. -/
theorem dualGuardedSharedUsefulnessIndexedContextImpossible (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    ¬ (∃ A : EthicaPartIV.Agreement F.V.evaluation F.V.effort, Nonempty (F.SharedUsefulnessLaws A)) := by
  intro F
  rintro ⟨A,_⟩
  exact dualGuardedLegacyAgreementImpossible enabled ⟨A⟩

/-- The two operations of one's body have actual different
registered contributors, but the designated predecessor notion
includes existence as well as determination, and selects 108 in
both instances. It cannot be used to identify source 120. -/
theorem dualGuardedIV29BodyOperationSourceNeedNotBePredecessor (enabled : Prop) :
    let M := featureConceptualEdgeBase
    let C := M.actualCase
    let F := dualGuardedThroughIV enabled
    F.BodilyEffectWitness (3 : Nat) (4 : Nat) (108 : Nat) false ∧
    F.BodilyEffectWitness (3 : Nat) (4 : Nat) (120 : Nat) true ∧
    ∃ n₀ n₁ : M.FiniteOperativeState C,
      n₀.val = ((4 : Nat),false) ∧ n₁.val = ((4 : Nat),true) ∧
      (∃ p, M.FiniteOperativePredecessor C p n₀ ∧ p.val.1 = (108 : Nat)) ∧
      (∃ p, M.FiniteOperativePredecessor C p n₁ ∧ p.val.1 = (108 : Nat)) ∧
      ¬ (∃ p, M.FiniteOperativePredecessor C p n₁ ∧ p.val.1 = (120 : Nat)) := by
  let M := featureConceptualEdgeBase
  let F := dualGuardedThroughIV enabled
  let w := M.actualCase
  let n (o : Bool) : M.FiniteOperativeState w := ⟨((4 : Nat),o),taggedFinite 4 (by decide),trivial⟩
  have source108 : F.BodilyEffectWitness (3 : Nat) (4 : Nat) (108 : Nat) false :=
    ⟨.inl compositeOperation108.own,featureOwnBody,compositeBodyAt 108 (by decide) rfl,
      .inl rfl,compositeActualIV07ScopedCountermeasure.1⟩
  have source120 : F.BodilyEffectWitness (3 : Nat) (4 : Nat) (120 : Nat) true :=
    ⟨.inl compositeOperation120.own,featureOwnBody,compositeBodyAt 120 (by decide) rfl,
      .inl rfl,.inr ⟨rfl,rfl,.inr rfl⟩⟩
  have earlier (o : Bool) :
      ∃ p, M.FiniteOperativePredecessor w p (n o) ∧ p.val.1 = (108 : Nat) := by
    obtain ⟨p,hp⟩ := EthicaPartI.Extended.I28FinitePredecessor featureExtendedI w
      featureExtendedI.property.b13ActualCaseAdmissible (n o)
    exact ⟨p,hp,(compositeDesignatedOperativePredecessor w p (n o) hp).trans (by decide : occurrenceNext 4 = 108)⟩
  exact ⟨source108,source120,n false,n true,rfl,rfl,earlier false,earlier true,by
    rintro ⟨p,hp,id⟩
    have only := (compositeDesignatedOperativePredecessor w p (n true) hp).trans
      (by decide : occurrenceNext 4 = 108)
    exact (by decide : (120 : Nat) ≠ 108) (id.symm.trans only)⟩

/-- The same profile contains an obstruction without any
destructive bearer for source 108 and a separately matched
destructive episode: source 116 acts on and destroys body 112.
Contrariety of the latter pair cannot be transferred to the former. -/
theorem dualGuardedIV30ObstructionAndDestructionHaveDifferentBearers (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    F.BodilyEffectWitness (3 : Nat) (4 : Nat) (108 : Nat) false ∧
    F.V.evaluation.Bad (3 : Nat) (108 : Nat) ∧
    (∀ b : Nat, ¬ F.V.effort.destroys (108 : Nat) b) ∧
    F.DestructiveBodilyEpisode (107 : Nat) (112 : Nat) (116 : Nat) true ∧
    (¬ F.V.effort.remainsWithin (116 : Nat) (112 : Nat)) ∧
    F.V.effort.Contraries (116 : Nat) (112 : Nat) := by
  let F := dualGuardedThroughIV enabled
  have noDestruction (b : Nat) : ¬ F.V.effort.destroys (108 : Nat) b := by
    rintro ⟨_,not4,not8,kills⟩
    change (108 : Nat) = occurrenceNext b at kills
    unfold occurrenceNext chainNext at kills
    split at kills <;> first | omega | (split at kills <;> omega)
  have witness : F.BodilyEffectWitness (107 : Nat) (112 : Nat) (116 : Nat) true :=
    ⟨.inr ⟨rfl,rfl⟩,compositeBodyAt 112 (by decide) rfl,compositeBodyAt 116 (by decide) rfl,
      .inr ⟨rfl,rfl⟩,.inl (.inl (.inr ⟨by decide,rfl⟩))⟩
  have kill : F.V.effort.destroys (116 : Nat) (112 : Nat) :=
    ⟨by decide,(by decide : (112 : Nat) ≠ 4),(by decide : (112 : Nat) ≠ 8),rfl⟩
  have actual : F.M.Exists (112 : Nat) := trivial
  have hit := F.IV30DestructiveBodyEpisode (107 : Nat) (112 : Nat) (116 : Nat) true actual ⟨witness,kill⟩
  exact ⟨(dualGuardedIV29BodyOperationSourceNeedNotBePredecessor enabled).1,
    (dualGuardedIV29BothBodilyBranches enabled).2.1,noDestruction,⟨witness,kill⟩,hit⟩

/-- Selected own-body preservation, not a general judgment about
the usefulness of an external contributor to the same operation. -/
def dualGuardedOwnConservationAt (enabled : Prop) (h b x : Nat) (o : Bool) : Prop :=
  (dualEssenceVocabulary enabled).directMindObject h b ∧ x = b ∧ o = true ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true b

theorem dualGuardedIV31SameOperationDoesNotTransferSourceGood (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    F.BodilyEffectWitness (3 : Nat) (4 : Nat) (4 : Nat) true ∧
    F.BodilyEffectWitness (3 : Nat) (4 : Nat) (120 : Nat) true ∧
    F.V.effort.tendsToPersist (120 : Nat) ∧
    (∃ a, F.M.ofAttribute (4 : Nat) a ∧ F.M.ofAttribute (120 : Nat) a) ∧
    dualGuardedOwnConservationAt enabled 3 4 4 true ∧
    F.V.evaluation.Good (3 : Nat) (4 : Nat) ∧
    ¬ dualGuardedOwnConservationAt enabled 3 4 120 true ∧
    ¬ F.V.evaluation.Good (3 : Nat) (120 : Nat) := by
  let F := dualGuardedThroughIV enabled
  have self : F.BodilyEffectWitness (3 : Nat) (4 : Nat) (4 : Nat) true :=
    ⟨.inl compositeOperation120.own,featureOwnBody,featureOwnBody,.inl rfl,
      .inr ⟨rfl,rfl,.inl rfl⟩⟩
  have outer := (dualGuardedIV29BodyOperationSourceNeedNotBePredecessor enabled).2.1
  have bodyHere : featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (4 : Nat) :=
    .inr (.inl rfl)
  have keep := F.IV31GoodFromWitnessedTransfer (dualGuardedOwnConservationAt enabled)
    (3 : Nat) (4 : Nat) (4 : Nat) true (taggedFinite 4 (by decide)) self
    (fun w _ => ⟨w.ownBody,rfl,rfl,bodyHere⟩)
    (fun serves => ⟨⟨compositeOperation120.own,serves.2.2.2⟩,
      ⟨⟨compositeOperation120.own,serves.2.2.2⟩,compositeActualIII09EffortAcrossIdeaKinds.1⟩⟩)
  obtain ⟨a,_,_,first,second,_⟩ := F.IV29BodilyEffectCommonAttribute
    (0 : Nat) (3 : Nat) (4 : Nat) (120 : Nat) true (mixedGodAt (O := Bool)) outer
    (.inr (.inl rfl)) (.inr (.inr ⟨by decide,by decide⟩))
  exact ⟨self,outer,F.V.core.III06 (120 : Nat) (taggedFinite 120 (by decide)),
    ⟨a,first,second⟩,keep.1,keep.2,fun serves => (by decide : (120 : Nat) ≠ 4) serves.2.1,
    fun good => (by decide : (120 : Nat) ≠ 4) good.1.1.2⟩

/-- For the first person, the unindexed evaluation has a
witnessed conservation episode. The same actual bearer and
source also have another operation, on which this witness fails. -/
theorem dualGuardedIV31cGoodSelectsButDoesNotReplaceOperation (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    (∀ x : Nat, F.V.evaluation.Good (3 : Nat) x ↔
      ∃ b o, F.BodilyEffectWitness (3 : Nat) b x o ∧ dualGuardedOwnConservationAt enabled 3 b x o) ∧
    F.V.evaluation.Good (3 : Nat) (4 : Nat) ∧
    (∀ o : Bool, F.BodilyEffectWitness (3 : Nat) (4 : Nat) (4 : Nat) o) ∧
    (∀ o : Bool, dualGuardedOwnConservationAt enabled 3 4 4 o ↔ o = true) := by
  let F := dualGuardedThroughIV enabled
  have bundle := dualGuardedIV31SameOperationDoesNotTransferSourceGood enabled
  have other : F.BodilyEffectWitness (3 : Nat) (4 : Nat) (4 : Nat) false :=
    ⟨.inl compositeOperation108.own,featureOwnBody,featureOwnBody,.inl rfl,.inl (.inr ⟨rfl,rfl,rfl⟩)⟩
  refine ⟨?_,bundle.2.2.2.2.2.1,?_,?_⟩
  · intro x
    refine F.IV31cGoodIffSomeCertifiedEpisode (dualGuardedOwnConservationAt enabled) (3 : Nat) x ?_ ?_
    · intro g
      have x4 : x = 4 := g.1.1.2
      subst x
      exact ⟨(4 : Nat),true,bundle.1,bundle.2.2.2.2.1⟩
    · intro b o _ serves
      have direct : featureConceptualEdgeEpisode.directMindObject (3 : Nat) b := by
        rcases serves.1 with own | wrong
        · exact own
        · exact ((by decide : (3 : Nat) ≠ 107) wrong.1).elim
      have same := serves.2.1
      have useful : F.V.evaluation.usefulTo (3 : Nat) b := ⟨direct,serves.2.2.2⟩
      have certified : F.V.evaluation.Good (3 : Nat) b :=
        ⟨useful,useful,compositeActualIII09EffortAcrossIdeaKinds.1⟩
      exact same.symm ▸ certified
  · intro o
    cases o
    · exact other
    · exact bundle.1
  · intro o
    exact ⟨fun p => p.2.2.1,fun eq => eq.symm ▸ bundle.2.2.2.2.1⟩

/-- Same person and shared vocabulary; different exact effects.
The passive effect cannot be the positive ground, but this does
not eliminate a separately witnessed common adequate idea. -/
theorem dualGuardedIV32PassiveEffectDoesNotEraseCommonReason (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    F.V.core.affect.Suffers (3 : Nat) (5 : Nat) ∧
    ¬ F.V.effort.effectOfPersistence (3 : Nat) (5 : Nat) ∧
    F.V.effort.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    F.V.effort.effectOfPersistence (107 : Nat) (111 : Nat) ∧
    GuardedReasonAt enabled 3 106 (Sum.inr 0) ∧ GuardedReasonAt enabled 107 111 (Sum.inr 0) := by
  let F := dualGuardedThroughIV enabled
  have passive : F.V.core.affect.Suffers (3 : Nat) (5 : Nat) :=
    dualIII01FirstActionAndPassionWithSecondAction.2.2.2.1
  have excluded := F.IV32NoPositiveGroundAtPassiveEffect (3 : Nat) (5 : Nat)
    (taggedFinite 3 (by decide)) (fun ess => ⟨ess,.inl ess,ess⟩) passive
  have actual := dualRetainsII40AndSharedIII07
  have common := dualGuardedCommonIdeaTwoDistinctActs enabled
  exact ⟨passive,excluded,actual.2.2.1,actual.2.2.2,common.1,common.2.1⟩

theorem dualGuardedPassiveAgreementIndexedContextImpossible (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    ¬ (∃ A : EthicaPartIV.Agreement F.V.evaluation F.V.effort, Nonempty (F.PassiveAgreementLaws A)) := by
  intro F
  rintro ⟨A,_⟩
  exact dualGuardedLegacyAgreementImpossible enabled ⟨A⟩

/-- Even with a shared distal stimulus and passivity in both
people, this profile supplies no registered mental origin for
the second passive effect. All its registered mental realizations
instead lead to the distinct active effect 111. -/
theorem dualGuardedIV33TwoPassionsWithoutTwoLinkedOrigins (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    DualStimulus (120 : Nat) (4 : Nat) true ∧
    DualStimulus (120 : Nat) (112 : Nat) true ∧
    F.agency.causedThroughIdea (3 : Nat) (Sum.inl 8) (5 : Nat) ∧
    F.V.core.affect.Suffers (3 : Nat) (5 : Nat) ∧
    F.V.core.affect.Suffers (107 : Nat) (109 : Nat) ∧
    (∀ i e, F.agency.causedThroughIdea (107 : Nat) i e → e = (111 : Nat)) ∧
    (∀ i e, F.agency.causedThroughIdea (107 : Nat) i e → ¬ F.V.core.affect.Suffers (107 : Nat) e) := by
  let F := dualGuardedThroughIV enabled
  have noNature : ¬ featureConceptualEdgeBase.EffectFollowsFromNature (107 : Nat) (109 : Nat) :=
    fun edge => (by decide : (109 : Nat) ≠ 111) (dualOwnNature107Only111 109 edge)
  have passive : F.V.core.affect.Suffers (107 : Nat) (109 : Nat) :=
    ⟨.inl rfl,.inr rfl,noNature⟩
  have unique (i : IdeaCoordinate) (e : Nat) (cause : F.agency.causedThroughIdea (107 : Nat) i e) :
      e = (111 : Nat) := by
    obtain ⟨_,_,registered⟩ := cause
    rcases registered with ⟨other,_,_⟩ | ⟨_,_,_,same⟩
    · exact ((by decide : (107 : Nat) ≠ 3) other).elim
    · exact same
  have active : F.V.core.affect.Acts (107 : Nat) (111 : Nat) :=
    dualIII01FirstActionAndPassionWithSecondAction.2.2.2.2.2.1
  have path := dualIII51SharedDistalStimulusAtCommonOperation
  have first := dualIII01FirstActionAndPassionWithSecondAction
  exact ⟨path.1,path.2.1,first.2.2.1,first.2.2.2.1,passive,unique,fun i e cause pass =>
    F.V.core.affect.actionAndPassionCannotBeSameEffectInSameScope (107 : Nat) (111 : Nat)
      active (unique i e cause ▸ pass)⟩

/-- A route to each body does not make both passive episodes
inhabited. In the second person this failure is independent of the
chosen attribution relation, since every registered idea-effect
has already been classified as active. -/
theorem dualGuardedIV33NoSecondLocatedPassiveEpisode (enabled : Prop)
    (attributed : Nat → Nat → Nat → Bool → Bool → IdeaCoordinate → Nat →
      EthicaClosed.ThroughIIIEmbodied.Direction → Prop) :
    let F := dualGuardedThroughIV enabled
    DualStimulus (120 : Nat) (4 : Nat) true ∧
    DualStimulus (120 : Nat) (112 : Nat) true ∧
    F.V.core.affect.Suffers (107 : Nat) (109 : Nat) ∧
    ∀ x b o t i e d, ¬ F.LocatedPassiveEpisode DualStimulus attributed (107 : Nat) x b o t i e d := by
  let F := dualGuardedThroughIV enabled
  have test := dualGuardedIV33TwoPassionsWithoutTwoLinkedOrigins enabled
  refine ⟨test.1,test.2.1,test.2.2.2.2.1,?_⟩
  intro x b o t i e d ep
  have pass := F.IV33SuffersAtLocatedEpisode (.inr rfl) trivial ep
  exact test.2.2.2.2.2.2 i e ep.source pass

/-- Exact two-person test: the actual destruction witnessed at
the second person's body comes from 116, not the first person's
own body 4. No interpretation of feelings is inferred from this. -/
theorem dualGuardedIV34SharedStimulusAndPassionsWithoutPairedDestruction (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    DualStimulus (120 : Nat) (4 : Nat) true ∧
    DualStimulus (120 : Nat) (112 : Nat) true ∧
    F.V.core.affect.Suffers (3 : Nat) (5 : Nat) ∧
    F.V.core.affect.Suffers (107 : Nat) (109 : Nat) ∧
    F.DestructiveBodilyEpisode (107 : Nat) (112 : Nat) (116 : Nat) true ∧
    (∀ b c o p, ¬ F.ReciprocalDestructiveEpisodes (3 : Nat) (107 : Nat) b c o p) := by
  let F := dualGuardedThroughIV enabled
  have passions := dualGuardedIV33TwoPassionsWithoutTwoLinkedOrigins enabled
  have destruction := dualGuardedIV30ObstructionAndDestructionHaveDifferentBearers enabled
  refine ⟨passions.1,passions.2.1,passions.2.2.2.1,passions.2.2.2.2.1,
    destruction.2.2.2.1,?_⟩
  intro b c o p episodes
  have first := dualII13ReturnsDifferentBodies.1 b episodes.towardH.1.ownBody
  have second := dualII13ReturnsDifferentBodies.2.1 c episodes.towardK.1.ownBody
  subst b
  subst c
  obtain ⟨_,_,_,source⟩ := episodes.towardK.2
  change (4 : Nat) = occurrenceNext 112 at source
  exact (by decide : (4 : Nat) ≠ occurrenceNext 112) source


/-- Realized adequate deeds on both sides and a finite produced
effect in thought are compatible with no bodily contribution or
certified usefulness of that very product to the first person. -/
theorem dualGuardedIV35SharedReasonAndActualProductWithoutCounterpartGood (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    F.ReasonedDeedWitness (3 : Nat) (106 : Nat) (Sum.inr 0) ∧
    F.ReasonedDeedWitness (107 : Nat) (111 : Nat) (Sum.inr 0) ∧
    F.V.practical.reasonDirects (3 : Nat) (106 : Nat) ∧
    F.V.practical.reasonDirects (107 : Nat) (111 : Nat) ∧
    F.M.causes (107 : Nat) (.operation (103 : Nat) true) ∧
    F.V.evaluation.Good (3 : Nat) (4 : Nat) ∧
    (∀ b o, ¬ F.BodilyEffectWitness (3 : Nat) b (103 : Nat) o) ∧
    ¬ F.V.evaluation.Good (3 : Nat) (103 : Nat) := by
  let F := dualGuardedThroughIV enabled
  obtain ⟨⟨hh,hi,ha,he⟩,⟨kh,ki,ka,ke⟩,_,_,_⟩ := dualGuardedCommonIdeaTwoDistinctActs enabled
  have fh := taggedFinite 3 (by decide)
  have fk := taggedFinite 107 (by decide)
  have rh := (F.IV24FromIdea (3 : Nat) (106 : Nat) (Sum.inr 0) hh fh hi he).mp ha
  have rk := (F.IV24FromIdea (107 : Nat) (111 : Nat) (Sum.inr 0) kh fk ki ke).mp ka
  have production := dualIV35FiniteThoughtProductOnSharedCognitiveProfile.2.2.2.2.2.2.1
  have benefit := dualGuardedIV31SameOperationDoesNotTransferSourceGood enabled
  have noHit (b : Nat) (o : Bool) : ¬ F.BodilyEffectWitness (3 : Nat) b (103 : Nat) o := by
    intro hit
    exact dualIV35NoBodilyEvaluationWitnessForThisProduct ⟨b,o,hit.ownBody,hit.occurs,hit.source⟩
  refine ⟨⟨hh,fh,hi,he,ha⟩,⟨kh,fk,ki,ke,ka⟩,rh.1,rk.1,production,benefit.2.2.2.2.2.1,noHit,?_⟩
  intro good
  obtain ⟨b,o,hit,_⟩ := ((dualGuardedIV31cGoodSelectsButDoesNotReplaceOperation enabled).1 103).mp good
  exact noHit b o hit


/-- The two actual minds have exactly the same greatest-token
set, although 3 also has a finite candidate not available to 107. -/
theorem dualGuardedIV36ExactSharedGreatestTokens (enabled : Prop) :
    let F := dualEssenceThroughII13 enabled
    (∀ h : Nat, dualPerson h → ∀ q : IdeaCoordinate,
      F.cognitiveGreatest h q ↔ q = Sum.inl 0 ∨ q = Sum.inr 0) ∧
    F.cognitiveCandidate (3 : Nat) (Sum.inr 4) ∧
    ¬ F.cognitiveCandidate (107 : Nat) (Sum.inr 4) := by
  let F := dualEssenceThroughII13 enabled
  refine ⟨?_,dualGuardedIV36SameMaximumDespiteDifferentAvailableIdeas enabled⟩
  intro h person q
  have tops := dualGuardedIV36CognitiveMaximumNotTokenUnique enabled h person
  have rank := F.IV36GreatestIffDivineBearer h (0 : Nat) q (Sum.inl 0)
    (mixedGodAt (O := Bool)) tops.1 rfl
  constructor
  · intro top
    have base := (rank.mp top).2
    cases q with
    | inl n =>
      change n = (0 : Nat) at base
      exact .inl (congrArg Sum.inl base)
    | inr n =>
      change n = (0 : Nat) at base
      exact .inr (congrArg Sum.inr base)
  · rintro (rfl | rfl)
    · exact rank.mpr ⟨tops.1,rfl⟩
    · exact ⟨tops.2.1,tops.2.2.1⟩


/-- Both greatest ideas and both realized rational deeds are
held fixed. Independently specified plans can select either idea
of the same bearer, and a plan for 107 does not name person 3. -/
theorem dualGuardedIV37SameGreatestIdeasDifferentPlans (enabled : Prop) :
    let F := dualEssenceThroughII13 enabled
    let plan := fun (s r : Nat) (i : IdeaCoordinate) => s = 3 ∧ r = 107 ∧ i = Sum.inl 0
    let swapped := fun (s r : Nat) (i : IdeaCoordinate) => s = 3 ∧ r = 107 ∧ i = Sum.inr 0
    GuardedReasonAt enabled 3 106 (Sum.inr 0) ∧
    GuardedReasonAt enabled 107 111 (Sum.inr 0) ∧
    F.SharedCognitivePlan plan (3 : Nat) (107 : Nat) (Sum.inl 0) ∧
    ¬ F.SharedCognitivePlan plan (3 : Nat) (107 : Nat) (Sum.inr 0) ∧
    ¬ F.SharedCognitivePlan plan (3 : Nat) (3 : Nat) (Sum.inl 0) ∧
    F.SharedCognitivePlan swapped (3 : Nat) (107 : Nat) (Sum.inr 0) ∧
    ¬ F.SharedCognitivePlan swapped (3 : Nat) (107 : Nat) (Sum.inl 0) := by
  let F := dualEssenceThroughII13 enabled
  have actions := dualGuardedCommonIdeaTwoDistinctActs enabled
  have top := (dualGuardedIV36ExactSharedGreatestTokens enabled).1
  have h0 := (top 3 (.inl rfl) (Sum.inl 0)).mpr (.inl rfl)
  have k0 := (top 107 (.inr rfl) (Sum.inl 0)).mpr (.inl rfl)
  have h1 := (top 3 (.inl rfl) (Sum.inr 0)).mpr (.inr rfl)
  have k1 := (top 107 (.inr rfl) (Sum.inr 0)).mpr (.inr rfl)
  exact ⟨actions.1,actions.2.1,⟨h0,k0,rfl,rfl,rfl⟩,fun hp => Sum.noConfusion hp.2.2.2.2,
    fun hp => (by decide : (3 : Nat) ≠ 107) hp.2.2.2.1,
    ⟨h1,k1,rfl,rfl,rfl⟩,fun hp => Sum.noConfusion hp.2.2.2.2⟩


/-- An extra, actually perceived operation is added to a comparison
roster. The represented-idea image remains exactly the same. The
source of that operation can be an evaluated obstruction, without
stipulating an actual improvement of the body's aptitude. -/
theorem compositeIV38StrictInputGainWithoutNewIdeaOrCertifiedBenefit :
    let F := compositePracticalAgency
    let A := compositeAptitudeRoster
    F.Broadens A (4 : Nat) (0 : Nat) (1 : Nat) ∧
    (∀ i : IdeaCoordinate, F.InputIdeaInRoster A (3 : Nat) (4 : Nat) (0 : Nat) i ↔ i = Sum.inl 8) ∧
    (∀ i : IdeaCoordinate, F.InputIdeaInRoster A (3 : Nat) (4 : Nat) (1 : Nat) i ↔ i = Sum.inl 8) ∧
    featureConceptualEdgeBase.causes (108 : Nat) (.operation (4 : Nat) false) ∧
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    ¬ A.changesFromTo (4 : Nat) (108 : Nat) (0 : Nat) (1 : Nat) := by
  let F := compositePracticalAgency
  let A := compositeAptitudeRoster
  have gain := compositeIV42ActualOperationsPermitNonreversibleRoster.1
  have old : F.InputIdeaInRoster A (3 : Nat) (4 : Nat) (0 : Nat) (Sum.inl 8) :=
    ⟨true,⟨rfl,.inl ⟨rfl,rfl⟩,Sum.inl 8,compositeOperation120.represents,compositeOperation120.accessible⟩,
      compositeOperation120.represents,compositeOperation120.accessible⟩
  have unique (level : Nat) (i : IdeaCoordinate)
      (x : F.InputIdeaInRoster A (3 : Nat) (4 : Nat) level i) : i = Sum.inl 8 := by
    obtain ⟨o,_,rep,_⟩ := x
    exact rep.1
  exact ⟨gain,fun i => ⟨unique 0 i,fun eq => eq.symm ▸ old⟩,
    fun i => ⟨unique 1 i,fun eq => eq.symm ▸ F.IV38InputIdeaRosterInclusion A
      (3 : Nat) (4 : Nat) (0 : Nat) (1 : Nat) gain (Sum.inl 8) old⟩,
    compositeActualIV07ScopedCountermeasure.1,
    (compositeActualIV08ScopedObstruction True True).2.1.mpr ⟨trivial,trivial⟩,id⟩


/-- Hold a nonempty but proper operation roster fixed at both
levels. This records a stipulated comparison for component 108,
not an observed change of body 4 or an inference about death. -/
def compositeIV39PreservedRoster : compositePracticalAgency.BodilyAptitudeVocabulary where
  inputAt (b : Nat) _ (o : Bool) := b = 108 ∧ o = true
  outputAt (b : Nat) _ (o : Bool) := b = 108 ∧ o = false
  changesFromTo (b x s t : Nat) := b = 108 ∧ x = 120 ∧ s = 0 ∧ t = 1

theorem compositeIV39ReplacementWithRetainedFormWithoutStrictGain :
    let F := compositePracticalAgency
    let A := compositeIV39PreservedRoster
    (∃ (sub : Nat) (before after : BodyOrganization featureConceptualEdgeBase compositePartHistory.Role)
      (r : compositePartHistory.Role),
      compositePartHistory.nestedPartOf sub (108 : Nat) ∧ before.occupant r = sub ∧
      after.occupant r ≠ sub ∧ Organization.SameUnion before after) ∧
    A.changesFromTo (108 : Nat) (120 : Nat) (0 : Nat) (1 : Nat) ∧
    A.inputAt (108 : Nat) (0 : Nat) true ∧ A.inputAt (108 : Nat) (1 : Nat) true ∧
    A.outputAt (108 : Nat) (0 : Nat) false ∧ A.outputAt (108 : Nat) (1 : Nat) false ∧
    ¬ F.Broadens A (108 : Nat) (0 : Nat) (1 : Nat) := by
  let F := compositePracticalAgency
  let A := compositeIV39PreservedRoster
  obtain ⟨sub,before,after,r,nested,old,new,same⟩ := compositeIV39ComponentReplacementKeepsItsForm.2.2
  exact ⟨⟨sub,before,after,r,nested,old,new,same⟩,⟨rfl,rfl,rfl,rfl⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    F.IV39NoStrictBroadeningWithSameOperations A (108 : Nat) (0 : Nat) (1 : Nat)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)⟩


/-- An arbitrary membership assignment can contain the actual
reasoning subject. It does not certify the external means as a
good; confirm the hindrance only at the named target of the effort. -/
theorem compositeIV40ScopedMemberBenefitAndObstruction
    (members : Nat → Nat → Prop) (c : Nat) (member : members 3 c) :
    let U := compositeUnderstanding True True
    members 3 c ∧ U.understandsIn (3 : Nat) (Sum.inr 6) ∧
    U.contributesToUnderstanding (3 : Nat) (4 : Nat) ∧
    U.externalMeans (3 : Nat) (120 : Nat) ∧
    ¬ (compositeScopedEthicalVocabulary True True).Good (3 : Nat) (120 : Nat) ∧
    ¬ U.contributesToUnderstanding (3 : Nat) (120 : Nat) ∧
    U.impedesUnderstanding (3 : Nat) (108 : Nat) := by
  let F := compositeAgencyWithEvaluation True True
  let U := compositeUnderstanding True True
  let A : F.asAgency.ConstitutionalContext := ⟨compositeC.finiteIdeas,compositeC.occurrences,compositeC.bodilyComposition⟩
  have seen := compositeActualII45ToII47DivineAspect.2.2.2.1
  have route := F.IV40AtMembersDerivedTarget U members A compositeActualDerivation
    c (3 : Nat) (106 : Nat) (4 : Nat) [Sum.inr 4] (Sum.inr 4) (Sum.inr 6)
    member rfl (taggedFinite 3 (by decide)) (by simp)
    compositeCommonInputRealizesAction compositeActualII40AndIII01Scope.1
    (fun p mem => (List.mem_singleton.mp mem).symm ▸ ⟨seen,compositeCommonSeedAdequate⟩)
    compositeActualOwnBodyHelpful ⟨rfl,rfl,rfl⟩
  have outer := compositeActualIV25IV26ExternalMeansAndSameReasonedEffort
  have obstruction : compositePracticalObstruction (3 : Nat) (108 : Nat) (4 : Nat) := ⟨rfl,rfl,rfl⟩
  exact ⟨route.1,route.2.1,route.2.2.1,outer.1,
    fun good => (by decide : (120 : Nat) ≠ 4) good.1.1.2,
    outer.2.2.1,route.2.2.2 (108 : Nat) ⟨obstruction,trivial⟩ ⟨obstruction,trivial,trivial⟩⟩


/-- The same actual sadness and bodily operation hold with or
without the separate attribution warrant. Their known cause at
the operation level is independent of the existence-cause route. -/
theorem compositeIV41ActualSadnessDoesNotFixPracticalEvaluation :
    featureConceptualEdgeBase.dependsForKnowledge (.operation (4 : Nat) false) (108 : Nat) ∧
    (compositeScopedConsciousEvaluation True True).joyAs (3 : Nat) (4 : Nat) true (Sum.inl 8) ∧
    (compositeScopedConsciousEvaluation True True).sadnessAs (3 : Nat) (4 : Nat) false (Sum.inl 8) ∧
    (compositeScopedConsciousEvaluation True False).sadnessAs (3 : Nat) (4 : Nat) false (Sum.inl 8) ∧
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    ¬ (compositeScopedEthicalVocabulary True False).Bad (3 : Nat) (108 : Nat) ∧
    ¬ featureConceptualEdgeBase.causes (8 : Nat) (.existence (4 : Nat)) := by
  let F := compositeThroughIIIAgency
  let V := compositeScopedEthicalVocabulary True True
  let B := compositeScopedConsciousEvaluation True True
  have matched := F.IV41OperationLevelValenceAndWarrant compositeConstitutionalContext V B
    compositeReflection compositeMeta (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (108 : Nat) false rfl
    (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool)) compositeOperation108.own rfl
    ⟨compositeOperation108.own,.inr ⟨rfl,rfl⟩⟩ compositeActualIV07ScopedCountermeasure.1
  have paired := compositeIV41ValenceScopesKeepOwnBodyAndOccurrence
  have absent := compositeActualIV08ScopedObstruction True False
  exact ⟨matched.1,paired.1,paired.2.1,absent.2.2.1.mpr trivial,
    paired.2.2.2.1,fun bad => (absent.2.1.mp bad).2,paired.2.2.2.2⟩


/-- The input side reuses the IV.38 comparison. The retained
operation at the old output side is selectable from II.14. No
transition is asserted for this comparison of two rosters. -/
def compositeIV42MixedOperationRoster : compositePracticalAgency.BodilyAptitudeVocabulary where
  inputAt := compositeAptitudeRoster.inputAt
  outputAt (b s : Nat) (o : Bool) := b = 4 ∧ s = 0 ∧
    AffectingOutput compositeParts b o ∧
    PerceivesBodilyOperation (N := featureConceptualEdgeEpisode) (3 : Nat) b o
  changesFromTo _ _ _ _ := False

theorem compositeIV42MixedActualOperationRostersAreIncomparable :
    let F := compositePracticalAgency
    let A := compositeIV42MixedOperationRoster
    A.inputAt (4 : Nat) (0 : Nat) true ∧
    A.inputAt (4 : Nat) (1 : Nat) true ∧
    A.inputAt (4 : Nat) (1 : Nat) false ∧
    ¬ A.inputAt (4 : Nat) (0 : Nat) false ∧
    (∃ o, A.outputAt (4 : Nat) (0 : Nat) o ∧ ¬ A.outputAt (4 : Nat) (1 : Nat) o) ∧
    (¬ F.Broadens A (4 : Nat) (0 : Nat) (1 : Nat)) ∧
    (¬ F.Broadens A (4 : Nat) (1 : Nat) (0 : Nat)) := by
  let F := compositePracticalAgency
  let A := compositeIV42MixedOperationRoster
  have old : A.inputAt (4 : Nat) (0 : Nat) true :=
    ⟨rfl,.inl ⟨rfl,rfl⟩,Sum.inl 8,compositeOperation120.represents,compositeOperation120.accessible⟩
  have next : A.inputAt (4 : Nat) (1 : Nat) false :=
    ⟨rfl,.inr rfl,Sum.inl 8,compositeOperation108.represents,compositeOperation108.accessible⟩
  have absent : ¬ A.inputAt (4 : Nat) (0 : Nat) false := by
    rintro ⟨_,⟨_,eq⟩ | eq,_⟩
    · exact Bool.noConfusion eq
    · exact (by decide : (0 : Nat) ≠ 1) eq
  obtain ⟨witness,each,_⟩ := compositeActualDualOperationCoverageII14.2
  let o := witness (0 : Fin 2)
  have output : A.outputAt (4 : Nat) (0 : Nat) o := ⟨rfl,rfl,each (0 : Fin 2)⟩
  have lost : ¬ A.outputAt (4 : Nat) (1 : Nat) o :=
    fun out => (by decide : (1 : Nat) ≠ 0) out.2.1
  have retained := compositeIV42ActualOperationsPermitNonreversibleRoster.1.1 true old
  exact ⟨old,retained,next,absent,⟨o,output,lost⟩,
    F.IV42MixedRangesIncomparable A (4 : Nat) (0 : Nat) (1 : Nat) false o next absent output lost⟩


/-- An independently fixed, nonempty input roster at each of two
comparison stages. Neither stage is an observation of actual
physiological recovery due to an alleged counter-pain. -/
def compositeIV43FixedInputRoster : compositePracticalAgency.BodilyAptitudeVocabulary where
  inputAt b _ o := compositeAptitudeRoster.inputAt b (1 : Nat) o
  outputAt _ _ _ := False
  changesFromTo _ _ _ _ := False

theorem compositeIV43LowerPressureWithoutNamedInputRecovery :
    let F := compositePracticalAgency
    let A := compositeIV43FixedInputRoster
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    compositeAffect.Suffers (3 : Nat) (5 : Nat) ∧
    featurePressure true true (5 : Nat) < featurePressure true false (5 : Nat) ∧
    A.inputAt (4 : Nat) (0 : Nat) true ∧ A.inputAt (4 : Nat) (1 : Nat) true ∧
    ∀ o, ¬ F.NamedInputRecovered A (4 : Nat) (0 : Nat) (1 : Nat) o := by
  let F := compositePracticalAgency
  let A := compositeIV43FixedInputRoster
  have same := compositeIV43SadnessAndRestraintAreNotIdentified
  have input : A.inputAt (4 : Nat) (0 : Nat) true :=
    ⟨rfl,.inr rfl,Sum.inl 8,compositeOperation120.represents,compositeOperation120.accessible⟩
  exact ⟨same.1,same.2.1,same.2.2.1,input,input,fun _ gain => gain.2 gain.1⟩


/-- More than one registered orientation does not provide a
second desired object. Fix the date and mind, regardless of what
independent opposition relation is used for comparison. -/
theorem compositeIV44OpposedOrientationsWithoutCompetingDesire
    (opposes : Nat → Nat → Prop) :
    compositeAffectiveRecall.Desire (3 : Nat) (120 : Nat) true ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (120 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .sadness ∧
    ¬ compositeAffectiveRecall.Desire (3 : Nat) (108 : Nat) true ∧
    ¬ ∃ d : Nat, d ≠ 120 ∧ compositeAffectiveRecall.Desire (3 : Nat) d true ∧ opposes d 120 := by
  have wish := compositeIV44DesireWithLoveNotAComparison
  have orientations := compositeIII17OppositionDoesNotGiveIV07Restraint
  exact ⟨wish.1,wish.2.1,orientations.1,orientations.2.1,
    fun desire => wish.2.2 ⟨108,by decide,desire⟩,
    fun ⟨d,notSame,desire,_⟩ => wish.2.2 ⟨d,notSame,desire⟩⟩


/-- A stipulated interpersonal aim and an already classified
obstruction do not provide an operation from the actor's own
body. Separate the nonhuman object 108 from both actual people. -/
theorem dualGuardedIV45StipulatedAimDoesNotSupplyDirectOperation (enabled : Prop) :
    let F := dualGuardedThroughIV enabled
    let selected := fun (actor receiver object : Nat) => actor = 107 ∧ receiver = 3 ∧ object = 108
    F.N.human (107 : Nat) ∧ F.N.human (3 : Nat) ∧ ¬ F.N.human (108 : Nat) ∧
    selected 107 3 108 ∧ F.V.evaluation.Bad (3 : Nat) (108 : Nat) ∧
    F.BodilyEffectWitness (3 : Nat) (4 : Nat) (108 : Nat) false ∧
    ∀ b c o, F.N.directMindObject (107 : Nat) c → ¬ F.BodilyEffectWitness (3 : Nat) b c o := by
  let F := dualGuardedThroughIV enabled
  have contrasts := dualGuardedIV30ObstructionAndDestructionHaveDifferentBearers enabled
  refine ⟨.inr rfl,.inl rfl,?_,⟨rfl,rfl,rfl⟩,contrasts.2.1,contrasts.1,?_⟩
  · rintro (a | b) <;> omega
  · intro b c o actor witness
    have bodyH := dualII13ReturnsDifferentBodies.1 b witness.ownBody
    have bodyK := dualII13ReturnsDifferentBodies.2.1 c actor
    subst b; subst c
    have operation := witness.source
    change (((112 : Nat) = 0 ∨ (3 ≤ 4 ∧ 112 = 108)) ∨ (112 = 4 ∧ 4 = 4 ∧ o = false)) ∨
      (4 = 4 ∧ o = true ∧ (112 = 4 ∨ 112 = 120)) at operation
    rcases operation with ((eq | ⟨_,eq⟩) | ⟨eq,_,_⟩) | ⟨_,_,eq | eq⟩ <;> omega


/-- A stipulated response plan does not change the time ordering
of the recorded affects. A positive attitude and its accompanying
sadness are both at the later date, not a resolved earlier episode. -/
theorem compositeIV46StipulatedReplyDoesNotSupplyAlignedRelief
    (response : Nat → Nat → Bool → Prop) (plan : response 3 108 true) :
    response 3 108 true ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .sadness ∧
    ¬ ∃ s t, compositeEmbodied.AlignedRelief compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) s t := by
  have actual := compositeIV46PositiveOrientationCoexistsWithSameSadness
  refine ⟨plan,actual.1,actual.2.1,?_⟩
  rintro ⟨s,t,aligned⟩
  exact compositeIII44NoOrderedHateToLoveTransition.2 ⟨s,t,aligned.1,aligned.2.1,aligned.2.2.1⟩


/-- Uncertainty about the selected future image and the joy
toward its bearer can be retained without furnishing an
attributed sadness at that very bearer and date. -/
theorem compositeIV47UnresolvedJoyWithoutSameTargetSadness :
    (∃ a : CompositeDatedView compositeOperation120, a.reference = .future ∧ a.unresolved) ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (120 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .sadness ∧
    ¬ compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (120 : Nat) true .sadness := by
  have scope := compositeIV47FutureImageDoesNotFixDoubtOrGriefTarget
  obtain ⟨a,_,f,_,_,doubt,_⟩ := scope.1
  have positive := compositeIV44DesireWithLoveNotAComparison.2.1
  have different := compositeIV46PositiveOrientationCoexistsWithSameSadness.2.1
  refine ⟨⟨a,f,doubt⟩,positive,different,?_⟩
  rintro ⟨token,felt,attributed⟩
  have loc := compositeOnlySadnessToken 3 token true felt
  exact scope.2.2 (loc ▸ attributed)


/-- The registered praise-side judgment does not inhabit the
legacy same-idea mismatch scope on this carrier. Its generic
agreement predicate cannot separate the mismeasure, while the
separate understanding and obstruction predicates can. -/
theorem compositeIV48PraiseProxyNotSameObjectMismatch
    (J : compositePracticalAgency.BiasedEsteemLaws) (target : Nat) :
    let U := compositeUnderstanding True True
    compositePresentedPraise.esteemOfSelfBeyondMeasure (3 : Nat) (120 : Nat) true ∧
    U.understandsIn (3 : Nat) (Sum.inr 6) ∧
    ¬ U.impedesUnderstanding (3 : Nat) (120 : Nat) ∧
    U.impedesUnderstanding (3 : Nat) (108 : Nat) ∧
    ¬ ∃ i, J.overesteem (3 : Nat) target (120 : Nat) ∧ J.evaluates (3 : Nat) target (120 : Nat) i := by
  have proxy := compositeIV48BiasedEsteemAndUnderstandingAtDistinctTargets
  have impact := compositeIV27KeepsDerivedIdeaAndExactTarget True True
  refine ⟨proxy.1,proxy.2.1,proxy.2.2,(impact.2.2.2.2.2 108).mpr ⟨rfl,trivial,trivial⟩,?_⟩
  rintro ⟨i,over,located⟩
  exact J.wrongMeasureAgainstSameObject (3 : Nat) target (120 : Nat) i (.inl over) located trivial


/-- The rating stays 2. A different comparison threshold leaves
the registered joy and the accepted content fixed, while changing
whether the rating is excessive. This is a comparison of audit
parameters, not new evidence about the true measure of a person. -/
theorem compositeIV49SameJoyAndAcceptanceAtEitherThreshold :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    (∀ reference, (compositePresentedPraiseAt reference).acceptsInOwnName
      (3 : Nat) (108 : Nat) (120 : Nat) true) ∧
    (∀ reference, (compositePresentedPraiseAt reference).esteemOfSelfBeyondMeasure
      (3 : Nat) (120 : Nat) true ↔ reference < 2) := by
  have original := compositeActualIV49SelfPredicationOfSamePraise
  refine ⟨original.1,fun _ => original.2.1,?_⟩
  intro reference
  exact ⟨fun ⟨_,_,_,above⟩ => above,
    fun above => ⟨108,original.2.1.1,original.2.1.2,above⟩⟩


/-- A specified concern addresses the second actual person, not the
gift proxy. The common idea is already available to that recipient;
a plan aimed at its acquisition is not a proof of a new benefit. -/
theorem dualGuardedIV50NamedConcernDoesNotEntailNewAccess :
    DualGuardedConcern True
      (fun h k i e => h = 3 ∧ k = 107 ∧ i = Sum.inr 0 ∧ e = 106) 3 107 (Sum.inr 0) ∧
    ¬ (dualGuardedThroughIV True).NewAdequateAccess (dualEssenceVocabulary False)
      (107 : Nat) (Sum.inr 0) ∧
    compositePresentedGratitude.gaveBenefit (3 : Nat) (120 : Nat) (106 : Nat) true
      EthicaClosed.ThroughIIIEmbodied.GiftMotive.love ∧
    ¬ dualPerson 120 ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧ (106 : Nat) ≠ 52 := by
  have concern := dualGuardedCommonPlanAndDistinctAccessGain True trivial
  have gift := compositeIV50AttestedGiftDoesNotIdentifyPity
  exact ⟨concern.1,concern.2.1,gift.1,by simp [dualPerson],gift.2.2.1,gift.2.2.2⟩

/-- Stipulating a named aid record can satisfy the exact definition
of favor, but does not manufacture a causal origin for the joy. -/
def compositeIV51NamedAid (certified : Prop) :
    EthicaClosed.ThroughIIIEmbodied.ObservedBeneficence compositeEmbodied where
  benefitsRecipient helper recipient good t :=
    helper = (108 : Nat) ∧ recipient = (107 : Nat) ∧ good = (120 : Nat) ∧ t = false ∧ certified
  seesBenefit h helper recipient good t :=
    h = (3 : Nat) ∧ helper = (108 : Nat) ∧ recipient = (107 : Nat) ∧ good = (120 : Nat) ∧ t = false ∧ certified

theorem compositeIV51ExactFavorDoesNotIdentifyReasonOrigin (certified : Prop) :
    (compositeEmbodied.FavorFor compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (compositeIV51NamedAid certified) (3 : Nat) (108 : Nat) (107 : Nat) (120 : Nat) (51 : Nat) false ↔ certified) ∧
    ¬ (∃ i, compositeScopedAgency.causedThroughIdea (3 : Nat) i (51 : Nat)) ∧
    ¬ compositeAffectiveRecall.efficientSource (108 : Nat) (51 : Nat) := by
  obtain ⟨⟨e,joy,source⟩,_,notEfficient⟩ := compositeActualIII41FavorAscribedToItsDepictedSubject
  have eq := compositeOnlyJoyToken 3 e false joy
  subst e
  refine ⟨⟨fun favor => favor.2.1.2.2.2.2,fun record => ?_⟩,
    compositeIV51BorrowedFavorHasNoRealizedIdeaOrigin.2,notEfficient⟩
  exact ⟨(by decide : (108 : Nat) ≠ 107),⟨rfl,rfl,rfl,rfl,record⟩,joy,source⟩

/-- The one checked joy cannot be the effect of any of the
registered idea routes. Even if a contemplation law made that
joy eligible, this carrier would not provide two ranked tokens. -/
theorem compositeIV52SoleJoyIsNotAnIdeaEffect
    (C : EthicaClosed.ThroughIIIEmbodied.ContemplationOfPower compositeEmbodied
      compositeAffectionLayer compositeAffectiveRecall compositeAttribution compositeSelfKnowledge) :
    compositeSelfKnowledge.knowsSelf (3 : Nat) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    (∀ x i, compositeEmbodied.SelfSatisfaction compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution compositeSelfKnowledge C (3 : Nat) x true →
      ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) i x) ∧
    (∀ x y, compositeEmbodied.SelfSatisfaction compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution compositeSelfKnowledge C (3 : Nat) x true →
      compositeEmbodied.SelfSatisfaction compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution compositeSelfKnowledge C (3 : Nat) y true → x = y) := by
  refine ⟨compositeIV52ReflectedUnderstandingNotRankedSelfSatisfaction.2.1,
    compositeActualIII48ReallocationKeepsSameJoy.1,?_,?_⟩
  · intro x i sat
    exact compositeNeitherJoyNorGriefIsARealizedIdeaEffect 3 i x
      (.inl (compositeOnlyJoyToken 3 x true sat.1))
  · intro x y satX satY
    exact (compositeOnlyJoyToken 3 x true satX.1).trans (compositeOnlyJoyToken 3 y true satY.1).symm

/-- One subject may have understanding, a registered rational
deed and a later sadness. An earlier review of another act is not
an earlier aim for the gifted deed, and none of the idea routes
for this subject realizes the sadness token. -/
theorem compositeIV53IV54ExactActsAndSadnessStayDistinct :
    (compositeUnderstanding True True).understandsIn (3 : Nat) (Sum.inr 6) ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    compositeEarlierReview.aimsAtAct (3 : Nat) (105 : Nat) false ∧
    ¬ compositeEarlierReview.aimsAtAct (3 : Nat) (106 : Nat) false ∧
    ¬ ∃ i, compositeScopedAgency.causedThroughIdea (3 : Nat) i (52 : Nat) := by
  refine ⟨compositeIV53UnderstandingAndSadnessAreNotTheSameEffect.1,
    compositeIV50AttestedGiftDoesNotIdentifyPity.2.1,
    compositeIV53UnderstandingAndSadnessAreNotTheSameEffect.2.1,
    compositeIV54EarlierAimAndLaterGriefNotOneDeed.1,?_,?_⟩
  · rintro ⟨_,_,_,wrong,_,_⟩
    exact (by decide : (106 : Nat) ≠ 105) wrong
  · rintro ⟨i,cause⟩
    exact compositeNeitherJoyNorGriefIsARealizedIdeaEffect 3 i 52 (.inr rfl) cause

/-- The reference value determines excess, but not knowledge of
oneself or the concrete virtue and adequate cause of the deed.
No comparison of maximum distortion across people is inferred. -/
theorem compositeIV55IV56EvaluationThresholdDoesNotEraseVirtue (reference : Nat) :
    ((compositePresentedPraiseAt reference).esteemOfSelfBeyondMeasure
      (3 : Nat) (120 : Nat) true ↔ reference < 2) ∧
    compositeSelfKnowledge.knowsSelf (3 : Nat) ∧
    ¬ compositeSelfKnowledge.directSelfKnowledge (3 : Nat) ∧
    compositeEthicalVocabulary.VirtuousPower (3 : Nat) (106 : Nat) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) :=
  ⟨compositeIV49SameJoyAndAcceptanceAtEitherThreshold.2.2 reference,
    compositeIV55SelfEstimateDoesNotEraseSelfRecognition.2.1,
    compositeIV55SelfEstimateDoesNotEraseSelfRecognition.2.2,
    compositeIV56ExcessiveSelfEstimateCoexistsWithVirtue.2.1,
    compositeIV56ExcessiveSelfEstimateCoexistsWithVirtue.2.2.2⟩

/-- Recognition of the praise is held fixed: its content did not
describe the realized rational deed. The source's sadness attribution
does not supply a judgment of the source's intent or accuracy. -/
theorem compositeIV57IV58PraiseContentDoesNotNameReasonedDeed :
    compositePresentedPraise.acceptsInOwnName (3 : Nat) (108 : Nat) (120 : Nat) true ∧
    ¬ compositePresentedPraise.acceptsInOwnName (3 : Nat) (108 : Nat) (106 : Nat) true ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (108 : Nat) true .sadness ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (51 : Nat) := by
  have praise := compositeIV57PraiseSourceAndContentNeedNotShareValence
  have joy := compositeIV58PraiseResponseIsNotSameRationalEffect
  refine ⟨praise.1,?_,praise.2.2.1,compositeIV50AttestedGiftDoesNotIdentifyPity.2.1,
    joy.2.1,joy.2.2.2⟩
  intro accepted
  have wrong : (106 : Nat) = 120 := accepted.1.2.2.1
  exact (by decide : (106 : Nat) ≠ 120) wrong

/-- Both bodily operations belong to the same body and observer
and are represented by the same idea. This does not make the
operations identical or identify the resulting causal episodes. -/
theorem compositeIV59SharedRepresentationDoesNotIdentifyOperation :
    PerceivesBodilyOperation (N := featureConceptualEdgeEpisode) (3 : Nat) (4 : Nat) true ∧
    PerceivesBodilyOperation (N := featureConceptualEdgeEpisode) (3 : Nat) (4 : Nat) false ∧
    compositeOperation120.i = compositeOperation108.i ∧
    (true : Bool) ≠ false ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    ¬ compositePractical.reasonDirects (3 : Nat) (5 : Nat) :=
  ⟨⟨Sum.inl 8,compositeOperation120.represents,compositeOperation120.accessible⟩,
    ⟨Sum.inl 8,compositeOperation108.represents,compositeOperation108.accessible⟩,rfl,by decide,
    compositeIV59SameSubjectDifferentActAndPassion.2.2.1,
    compositeIV59SameSubjectDifferentActAndPassion.2.2.2⟩

/-- The whole-body good and the part's causal contribution are
kept fixed. A local utility selection still omits the distinct
proper part 112, independently of whether the desire has that cause. -/
theorem compositeIV60LocalScopeCanOmitSecondProperPart :
    let accounts := fun p : Nat => p = 108
    compositeParts.bodyPartOf (108 : Nat) (4 : Nat) ∧
    compositeParts.bodyPartOf (112 : Nat) (4 : Nat) ∧
    featureConceptualEdgeBase.causes (108 : Nat) (.operation (4 : Nat) false) ∧
    (compositeScopedEthicalVocabulary True True).Good (3 : Nat) (4 : Nat) ∧
    accounts 108 ∧ ¬ (∀ p, compositeParts.bodyPartOf p (4 : Nat) → accounts p) := by
  refine ⟨compositeIV60PartOperationAndWholeBodilyGood.1,⟨rfl,.inr (.inl rfl)⟩,
    compositeIV60PartOperationAndWholeBodilyGood.2.1,
    compositeIV60PartOperationAndWholeBodilyGood.2.2.2.1,rfl,?_⟩
  exact fun all => (by decide : (112 : Nat) ≠ 108) (all (112 : Nat) ⟨rfl,.inr (.inl rfl)⟩)

/-- Mark agreement by adequacy is not identity of the ideas.
This pair is about essence, not an existence-target witness for IV62. -/
theorem compositeIV62EqualGenuineMarksDoNotIdentifyIdeas :
    (∀ m, featureConceptualEdgeEpisode.genuineIntrinsicIdeaMark m →
      (featureConceptualEdgeEpisode.hasIntrinsicIdeaMark (Sum.inr 4) m ↔
        featureConceptualEdgeEpisode.hasIntrinsicIdeaMark (Sum.inr 6) m)) ∧
    (Sum.inr 4 : IdeaCoordinate) ≠ Sum.inr 6 ∧
    featureConceptualEdgeBase.ideatum (Sum.inr 6) = .essence (6 : Nat) := by
  have a4 : featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4) :=
    (compositeAdequacyIffNotFragmentary _).mpr (by simp [compositeFragmentaryInput])
  have a6 := compositeActualII39II40CommonNotion.2.2.2
  exact ⟨fun m hm => ⟨fun _ => a6 m hm,fun _ => a4 m hm⟩,
    by decide, compositeII44ActualReasonedIdeaHasEssenceTarget.2.1⟩

/-- The same observer can have an adequate idea and a reasoned
act while the idea of this obstruction is inadequate. The shared
sadness token does not become the effect of the reasoned act's idea. -/
theorem compositeIV63IV64BadAwarenessDoesNotEraseOtherAgency :
    (compositeScopedEthicalVocabulary True True).Bad (3 : Nat) (108 : Nat) ∧
    (compositeScopedConsciousEvaluation True True).sadnessAs (3 : Nat) (4 : Nat) false (Sum.inl 8) ∧
    ¬ featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 8) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 219) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 219) (106 : Nat) ∧
    ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 219) (52 : Nat) := by
  have bad := compositeIV64ActualObstructionAndDifferentIdeaScopes
  exact ⟨bad.1,bad.2.1,bad.2.2.1,bad.2.2.2,
    compositeIV15TrueAdequateEvaluationDoesNotIdentifyDesire.2.2.1,
    compositeNeitherJoyNorGriefIsARealizedIdeaEffect 3 (Sum.inl 219) 52 (.inr rfl)⟩

/-- Same availability and representations as the existing
comparator. Only the stipulated mixed-date comparison changes.
This does not purport to satisfy IV66's transfer bridges. -/
def compositeMixedDateOrder (_ : Nat) (p : Bool) (u : EthicaPartIII.TimeReference)
    (q : Bool) (v : EthicaPartIII.TimeReference) : Prop :=
  match u,v with
  | .future,.present => p = false ∧ q = true
  | .present,.future => p = false ∧ q = true
  | _,_ => p = true ∧ q = false

def compositeDateSensitiveChoice : EthicaClosed.FeasibleChoiceOrder featureConceptualEdgeBase where
  available := compositeComparisonChoice.available
  better := compositeMixedDateOrder
  judgedRelativelyGood := compositeMixedDateOrder
  rationallyPrefers := compositeMixedDateOrder
  comparisonMakesThisOptionRelativelyGood _ _ _ _ _ _ _ r := r
  rationallySeeksTheRelativeGood _ _ _ _ _ r _ _ := r

theorem compositeIV65IV66SameOptionsDoNotFixDateOrder :
    (∀ h p t, compositeComparisonChoice.available h p t ↔ compositeDateSensitiveChoice.available h p t) ∧
    compositeDateSensitiveChoice.rationallyPrefers (3 : Nat) true .present false .present ∧
    compositeComparisonChoice.rationallyPrefers (3 : Nat) true .future false .present ∧
    ¬ compositeDateSensitiveChoice.rationallyPrefers (3 : Nat) true .future false .present ∧
    compositeDateSensitiveChoice.rationallyPrefers (3 : Nat) false .present true .future := by
  have yesAt (t : EthicaPartIII.TimeReference) : compositeDateSensitiveChoice.available (3 : Nat) true t :=
    ⟨rfl,Sum.inl 8,compositeOperation120.represents,compositeOperation120.accessible⟩
  have noAt (t : EthicaPartIII.TimeReference) : compositeDateSensitiveChoice.available (3 : Nat) false t :=
    ⟨rfl,Sum.inl 8,compositeOperation108.represents,compositeOperation108.accessible⟩
  exact ⟨fun _ _ _ => Iff.rfl,
    compositeDateSensitiveChoice.IV65 (3 : Nat) true false .present .present
      (yesAt .present) (noAt .present) ⟨rfl,rfl⟩,
    compositeIV66DatePreservedOrderDoesNotFixMotive.1,
    fun wrong => Bool.noConfusion wrong.1,
    compositeDateSensitiveChoice.IV65 (3 : Nat) false true .present .future
      (noAt .present) (yesAt .future) ⟨rfl,rfl⟩⟩

/-- Actual preservation and reasoned agency at a finite subject
do not add up to all-adequacy or immunity to external causes.
No representation of its own death is asserted by this witness. -/
theorem compositeIV67IV68RationalDeedWithFiniteExposure :
    compositePractical.desiresActualLife (3 : Nat) ∧
    compositePractical.reasonDirects (3 : Nat) (106 : Nat) ∧
    compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    (¬ ∀ i, featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i →
      featureConceptualEdgeEpisode.AdequateIdea i) ∧
    ¬ (∀ c, compositeConatus.destroys c (3 : Nat) → compositeConatus.remainsWithin c (3 : Nat)) :=
  ⟨compositeIV67LifeAndReasonedEffortNotFearEpisode.1,
    compositeIV67LifeAndReasonedEffortNotFearEpisode.2.1,
    compositeIV67LifeAndReasonedEffortNotFearEpisode.2.2.1,
    compositeIV68AdequateAndInadequateNotBornFreeAntecedent.2.2,
    compositeActualIV04FiniteMindIsExposed.2.2.2.2⟩

/-- Vary only the interaction channel; equally scored affects
do not force actual restraint in the uncoupled case. -/
theorem compositeIV69EqualForceKeepsSameSignsAcrossCoupling :
    compositeAttribution.equalForce (3 : Nat) (51 : Nat) (52 : Nat) true ∧
    (∀ c : Bool, featurePressure c true (5 : Nat) < featurePressure c false (5 : Nat) ↔ c = true) := by
  refine ⟨compositeIV69RestraintComparisonDependsOnActualCoupling.1,?_⟩
  intro c
  cases c
  · exact ⟨fun less => (compositeIV69RestraintComparisonDependsOnActualCoupling.2.2 less).elim,
      fun impossible => Bool.noConfusion impossible⟩
  · exact ⟨fun _ => rfl,fun _ => compositeIV69RestraintComparisonDependsOnActualCoupling.2.1⟩

theorem compositeIV70ExpectedThanksDoesNotIdentifyHumanRecipient :
    compositePresentedGratitude.expectsThanks (3 : Nat) (120 : Nat) (106 : Nat) (108 : Nat) true ∧
    compositePresentedGratitude.gaveBenefit (3 : Nat) (120 : Nat) (106 : Nat) true
      EthicaClosed.ThroughIIIEmbodied.GiftMotive.love ∧
    (∀ k : Nat, dualPerson k → ¬ compositePresentedGratitude.gaveBenefit (3 : Nat) k (106 : Nat) true
      EthicaClosed.ThroughIIIEmbodied.GiftMotive.love) := by
  have gift := compositeIV70LoveGiftDoesNotPrecludeExpectingThanks
  refine ⟨gift.2.1,gift.1,?_⟩
  intro k person received
  have eq : k = 120 := received.2.1
  subst k
  rcases person with h | h
  · exact (by decide : (120 : Nat) ≠ 3) h
  · exact (by decide : (120 : Nat) ≠ 107) h

/-- Adding a second actual human and both reasoned acts does
not add a recorded transfer between those two people. Truth of
a token in the base environment is a separate issue. -/
theorem compositeIV71IV72TwoRationalActsDoNotRecordReciprocalGift (enabled : Prop) :
    GuardedReasonAt enabled 3 106 (Sum.inr 0) ∧
    GuardedReasonAt enabled 107 111 (Sum.inr 0) ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inr 6) ∧
    ¬ compositePresentedGratitude.gaveBenefit (3 : Nat) (107 : Nat) (106 : Nat) true
      EthicaClosed.ThroughIIIEmbodied.GiftMotive.love ∧
    ¬ compositePresentedGratitude.gaveBenefit (107 : Nat) (3 : Nat) (111 : Nat) true
      EthicaClosed.ThroughIIIEmbodied.GiftMotive.love := by
  have acts := dualGuardedCommonIdeaTwoDistinctActs enabled
  refine ⟨acts.1,acts.2.1,compositeIV72TruePremiseIsNotSharedFaithfulness.1,
    compositeIV70ExpectedThanksDoesNotIdentifyHumanRecipient.2.2 107 (.inr rfl),?_⟩
  intro gift
  exact (by decide : (107 : Nat) ≠ 3) gift.1

/-- A named bodily-operation comparison does enlarge a roster;
that fact does not provide a second admissible civic case. -/
theorem compositeIV73WiderOperationRosterIsNotNewAdmissibleCase :
    (compositeUnderstanding True True).externalMeans (3 : Nat) (120 : Nat) ∧
    compositePracticalAgency.Broadens compositeAptitudeRoster (4 : Nat) (0 : Nat) (1 : Nat) ∧
    (∀ i : IdeaCoordinate, compositePracticalAgency.InputIdeaInRoster compositeAptitudeRoster
      (3 : Nat) (4 : Nat) (0 : Nat) i ↔ i = Sum.inl 8) ∧
    (∀ i : IdeaCoordinate, compositePracticalAgency.InputIdeaInRoster compositeAptitudeRoster
      (3 : Nat) (4 : Nat) (1 : Nat) i ↔ i = Sum.inl 8) ∧
    ¬ ∃ w, featureConceptualEdgeBase.isCase w ∧ ¬ compositeOldSupport w ∧
      (compositeOldSupport w ∨ compositeSocialSupport w) := by
  have wider := compositeIV38StrictInputGainWithoutNewIdeaOrCertifiedBenefit
  exact ⟨compositeIV73ExternalMeansDoesNotAddASecondAdmissibleCase.1,wider.1,
    wider.2.1,wider.2.2.1,compositeIV73ExternalMeansDoesNotAddASecondAdmissibleCase.2.2⟩

/-- Change only whether the source is being considered at the
fixed time. The attribution and the joy are kept unchanged. -/
def compositeV02AttentionAt (focused : Bool) :
    EthicaClosed.ThroughIIIEmbodied.AttentionalDetachment compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall where
  entertainsExternalAttribution h s e t :=
    compositeAffectiveRecall.attributesExternally h s e t ∧ focused = true
  reconnectsWithOtherThought := compositeConsideredCause.reconnectsWithOtherThought
  vacillatesThroughConsideredCause h s e t :=
    compositeAffectiveRecall.attributesExternally h s e t ∧ focused = true
  consideredOriginHasAttribution _ _ _ _ h := h.1
  thisVacillationRequiresConsideredCause _ _ _ _ h := h

theorem compositeV02FixedAttributionAndJoyUnderAttentionSwitch :
    compositeEmbodied.DirectedEpisode compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (120 : Nat) (51 : Nat) true .joy ∧
    (∀ focused, (compositeV02AttentionAt focused).entertainsExternalAttribution
      (3 : Nat) (120 : Nat) (51 : Nat) true ↔ focused = true) ∧
    ¬ (compositeV02AttentionAt false).vacillatesThroughConsideredCause
      (3 : Nat) (120 : Nat) (51 : Nat) true := by
  have q := compositeActualV02DetachedAttentionKeepsJoy
  exact ⟨⟨q.2.1,q.1⟩,fun _ => ⟨fun h => h.2,fun flag => ⟨q.1,flag⟩⟩,
    fun h => Bool.noConfusion h.2⟩

/-- The adequate idea of the very shared aspect extracted in V.4
is not an adequate origin of the already passive effect of V.3.
No conclusion is taken about the old effect's pressure without a link. -/
theorem compositeV03V04SharedAspectDoesNotReplacePassiveOrigin :
    ∀ o : Bool, ∃ i q, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) o ∧
      compositeNotion.isIdeaOfFeature q (4 : Nat) ∧ featureConceptualEdgeEpisode.AdequateIdea q ∧
      ¬ featureConceptualEdgeEpisode.AdequateIdea i ∧
      compositeScopedAgency.causedThroughIdea (3 : Nat) q (106 : Nat) ∧
      ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) q (5 : Nat) := by
  intro o
  obtain ⟨i,q,rep,_,notion,_,adequate,_,fragment⟩ := compositeActualV04SharedAspectOfBothOperations o
  have eq : q = (Sum.inr 4 : IdeaCoordinate) := notion.1
  subst q
  exact ⟨i,Sum.inr 4,rep,notion,adequate,fragment,
    compositeCommonInputRealizesAction,compositeV03NoAdequateOriginOfOldPassiveEffect⟩

/-- The ranking of causal readings keeps the old token and
external target; the chain can exist with a missing contributor
in the very idea of this target. -/
theorem compositeV05V06ComparedJoyDoesNotCertifyCompleteCausalKnowledge :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    compositeCausalImageLaws.strongerAffect (3 : Nat) (Sum.inl 8) true .unexamined .necessary ∧
    (∃ n : featureConceptualEdgeBase.FiniteOperativeState featureConceptualEdgeBase.actualCase,
      n.val.1 = (120 : Nat) ∧
      ∃ chain : Nat → featureConceptualEdgeBase.FiniteOperativeState featureConceptualEdgeBase.actualCase,
        chain 0 = n ∧ ∀ j, featureConceptualEdgeBase.FiniteOperativePredecessor
          featureConceptualEdgeBase.actualCase (chain (j+1)) (chain j)) ∧
    ¬ AdequatelyExplains compositeHistory (Sum.inl 8) (120 : Nat) :=
  ⟨compositeActualV02DetachedAttentionKeepsJoy.2.1,compositeActualV05SameJoyFourCausalReadings.1,
    compositeActualV06ChainDoesNotCompleteThePercept.1,compositeActualII39II40CommonNotion.1⟩

/-- Absence and the continuing image are registered independently
of contributing to an operation. A wider operation-cause roster is
not a wider set of efficient causes of the independently felt joy. -/
theorem compositeV07V08AbsentOperativeContributorNeedNotCauseJoy :
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (108 : Nat) ∧
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) (Sum.inl 8) true ∧
    featureConceptualEdgeBase.causes (108 : Nat) (.operation (4 : Nat) true) ∧
    featureConceptualEdgeBase.causes (120 : Nat) (.operation (4 : Nat) true) ∧
    ¬ compositeAffectiveRecall.efficientSource (108 : Nat) (51 : Nat) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy :=
  ⟨compositeActualV07AbsenceIsNotBlockedPresence.1,
    compositeActualV07AbsenceIsNotBlockedPresence.2.1,
    (compositeActualV08JointContributorsOfOneOperation.1 108 (.inr rfl)).1,
    (compositeActualV08JointContributorsOfOneOperation.1 120 (.inl rfl)).1,
    compositeActualIII41FavorAscribedToItsDepictedSubject.2.2,
    compositeActualV02DetachedAttentionKeepsJoy.2.1⟩

/-- A newly attended attribution is not an efficient source of
the fixed joy and does not alter the explanation of bodily operations. -/
theorem compositeV09V10WiderAttentionDoesNotAddJoyCause :
    compositeAttentionLayer.total (3 : Nat) (51 : Nat) true .broad =
      compositeAttentionLayer.total (3 : Nat) (51 : Nat) true .narrow ∧
    compositeAttentionLayer.considers (3 : Nat) (51 : Nat) (108 : Nat) true .broad ∧
    ¬ compositeAttentionLayer.considers (3 : Nat) (51 : Nat) (108 : Nat) true .narrow ∧
    ¬ compositeAffectiveRecall.efficientSource (108 : Nat) (51 : Nat) ∧
    compositeActualDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
    (∀ i j : IdeaCoordinate, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) false →
      featureConceptualEdgeEpisode.occurrenceRepresentedBy j (4 : Nat) true → i = j) := by
  refine ⟨compositeActualV09SameJoyUnderRedistributedAttention.1,
    ⟨rfl,rfl,rfl,.inr ⟨rfl,rfl⟩⟩,?_,
    compositeActualIII41FavorAscribedToItsDepictedSubject.2.2,
    compositeV10ReasonedDerivationDoesNotSeparateBodilyPercepts.1,
    compositeV10ReasonedDerivationDoesNotSeparateBodilyPercepts.2.2⟩
  rintro ⟨_,_,_,bad | ⟨_,bad⟩⟩
  · exact (by decide : (108 : Nat) ≠ 120) bad
  · cases bad

/-- The registered single recall and the adequate derivation are
available to the same subject. They do not make its adequate
conclusion an image of the very bodily operation. -/
theorem compositeV11V12ActualRecallAndAdequacyRemainDistinct :
    compositeC.RecallWindow compositeAffectionLayer (3 : Nat) (108 : Nat) (fun _ => True) [true] ∧
    (∀ ts : List Bool, compositeC.RecallWindow compositeAffectionLayer (3 : Nat) (108 : Nat)
      (fun _ => True) ts → ts.length ≤ 1) ∧
    compositeImagination.remembersAt (3 : Nat) (108 : Nat) true ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 6) ∧
    ¬ featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inr 6) (4 : Nat) false :=
  ⟨compositeV11RecalledJoyAndAtMostOneRecallTime.2.1,
    compositeV11RecalledJoyAndAtMostOneRecallTime.2.2,
    compositeV12AdequateConclusionNotOperationImage.1,
    compositeActualII39II40CommonNotion.2.2.2,
    compositeV12AdequateConclusionNotOperationImage.2.2⟩

/-- Change only the determination mark at the existing primary body. -/
def narrowedPrimaryBase : EthicaPartI :=
  { featureConceptualEdgeBase with
    hasDeterminateExistence := fun x => featureConceptualEdgeBase.hasDeterminateExistence x ∧ x ≠ (4 : Nat) }

def narrowedPrimaryCore : EthicaPartI.CoreModel := by
  let old := featureConceptualEdgeCore.property
  exact ⟨narrowedPrimaryBase,old.d1,old.d2Cross,old.d3,old.d5,
    old.a1,old.a2,old.a3,old.a4,old.a5,old.a6,old.a7⟩

def narrowedPrimaryEpisode : EthicaPartII.Vocabulary narrowedPrimaryBase where
  IntrinsicCase := featureConceptualEdgeEpisode.IntrinsicCase
  intrinsicCaseAdmissible := featureConceptualEdgeEpisode.intrinsicCaseAdmissible
  intrinsicExists := featureConceptualEdgeEpisode.intrinsicExists
  intrinsicConceptAvailable := featureConceptualEdgeEpisode.intrinsicConceptAvailable
  extendsAttribute := featureConceptualEdgeEpisode.extendsAttribute
  human := featureConceptualEdgeEpisode.human
  mind := featureConceptualEdgeEpisode.mind
  thinks := featureConceptualEdgeEpisode.thinks
  formsConcept := featureConceptualEdgeEpisode.formsConcept
  conceptFollowsThinking := featureConceptualEdgeEpisode.conceptFollowsThinking
  mindActsInConcept := featureConceptualEdgeEpisode.mindActsInConcept
  seeminglyReceivesFromIdeatum := featureConceptualEdgeEpisode.seeminglyReceivesFromIdeatum
  genuineIntrinsicIdeaMark := featureConceptualEdgeEpisode.genuineIntrinsicIdeaMark
  hasIntrinsicIdeaMark := featureConceptualEdgeEpisode.hasIntrinsicIdeaMark
  timeNoLater := featureConceptualEdgeEpisode.timeNoLater
  intrinsicNatureFixesDurationEnd := featureConceptualEdgeEpisode.intrinsicNatureFixesDurationEnd
  causesExistenceAlsoFixesDurationEnd := featureConceptualEdgeEpisode.causesExistenceAlsoFixesDurationEnd
  morePerfection := featureConceptualEdgeEpisode.morePerfection
  jointlyProduces := featureConceptualEdgeEpisode.jointlyProduces
  nonIdeaThoughtOf := featureConceptualEdgeEpisode.nonIdeaThoughtOf
  affectionOfMind := featureConceptualEdgeEpisode.affectionOfMind
  affectIdeatum := featureConceptualEdgeEpisode.affectIdeatum
  ideaHeldBy := featureConceptualEdgeEpisode.ideaHeldBy
  sensedAffection := featureConceptualEdgeEpisode.sensedAffection
  sensesOrPerceives := featureConceptualEdgeEpisode.sensesOrPerceives
  particularThought := featureConceptualEdgeEpisode.particularThought
  particularExtension := featureConceptualEdgeEpisode.particularExtension
  ideaMode := featureConceptualEdgeEpisode.ideaMode
  comprehensiveIdeaOf := featureConceptualEdgeEpisode.comprehensiveIdeaOf
  comprehensiveContent := featureConceptualEdgeEpisode.comprehensiveContent
  conceptInvolvesAttribute := featureConceptualEdgeEpisode.conceptInvolvesAttribute
  formalEssenceInAttribute := featureConceptualEdgeEpisode.formalEssenceInAttribute
  objectiveIncludedIn := featureConceptualEdgeEpisode.objectiveIncludedIn
  ideaRepresentsTemporalExistence := featureConceptualEdgeEpisode.ideaRepresentsTemporalExistence
  ideaConnection := featureConceptualEdgeEpisode.ideaConnection
  objectOccurrence := featureConceptualEdgeEpisode.objectOccurrence
  occurrenceRepresentedBy := featureConceptualEdgeEpisode.occurrenceRepresentedBy
  primaryIdeaFor := featureConceptualEdgeEpisode.primaryIdeaFor
  partOfInfiniteIntellect := featureConceptualEdgeEpisode.partOfInfiniteIntellect
  divineIdeaQuaMind := featureConceptualEdgeEpisode.divineIdeaQuaMind
  perceivesOccurrenceIdea := featureConceptualEdgeEpisode.perceivesOccurrenceIdea
  directMindObject := featureConceptualEdgeEpisode.directMindObject
  humanComposedOf := featureConceptualEdgeEpisode.humanComposedOf
  formalCauseAsAttribute := featureConceptualEdgeEpisode.formalCauseAsAttribute

theorem narrowedPrimaryPartIICore : narrowedPrimaryEpisode.CoreLaws := by
  let old := featureRepairedPartIICore
  refine ⟨old.d2,old.d3,old.d5,old.d6,old.a1,old.a2,old.a3,old.a4,?_⟩
  intro h x human finite
  exact old.a5 h x human ⟨finite.1,finite.2.1.1,finite.2.2⟩

theorem narrowedPrimaryPreservesSourceConsequences :
    narrowedPrimaryBase.I21Statement ∧ narrowedPrimaryBase.I22Statement ∧ narrowedPrimaryBase.I33Statement :=
  ⟨compositePartI21,compositePartI22,compositePartI33⟩

theorem compositeII11AttributeRouteNeedsMoreThanCore :
    narrowedPrimaryEpisode.human (3 : Nat) ∧
    narrowedPrimaryEpisode.primaryIdeaFor (Sum.inl 4) (3 : Nat) ∧
    narrowedPrimaryBase.ideatum (Sum.inl 4) = .existence (4 : Nat) ∧
    narrowedPrimaryEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    narrowedPrimaryBase.Exists (4 : Nat) ∧
    (∃ k, narrowedPrimaryBase.FiniteInKind k (4 : Nat)) ∧
    ¬ narrowedPrimaryBase.FiniteDeterminate (4 : Nat) ∧
    ¬ EthicaPartII.MindConstitutionBridges narrowedPrimaryEpisode := by
  have k := (taggedFinite 4 (by decide)).2.2
  have no : ¬ narrowedPrimaryBase.FiniteDeterminate (4 : Nat) := fun h => h.2.1.2 rfl
  refine ⟨rfl,⟨rfl,rfl⟩,rfl,⟨rfl,rfl⟩,trivial,k,no,?_⟩
  intro B
  obtain ⟨g,a,god,attr,route⟩ := B.b11NonsingularActualObjectNeedsAttributeRoute
    (3 : Nat) (Sum.inl 4) (4 : Nat) rfl ⟨rfl,rfl⟩ rfl trivial no
  have preserved := narrowedPrimaryPreservesSourceConsequences
  have stable : narrowedPrimaryBase.StableInfiniteEffect (4 : Nat) := by
    rcases route with direct | ⟨m,assigned,steady,relative⟩
    · exact preserved.1 g a (4 : Nat) god attr direct
    · exact preserved.2.1 g a m (4 : Nat) god attr assigned steady relative
  obtain ⟨kind,finite⟩ := k
  exact stable.1 kind finite

/-- Remove attribution and its matching perception, not the actual idea,
    its external representation, primary object, or formal cause. -/
def unqualifiedBodyOccurrence : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { featureConceptualEdgeEpisode with
    divineIdeaQuaMind := fun i h => featureConceptualEdgeEpisode.divineIdeaQuaMind i h ∧
      ¬ (i = (Sum.inl 8 : IdeaCoordinate) ∧ h = (3 : Nat))
    perceivesOccurrenceIdea := fun h i => featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
      ¬ (i = (Sum.inl 8 : IdeaCoordinate) ∧ h = (3 : Nat)) }

theorem unqualifiedBodyOccurrenceCore : unqualifiedBodyOccurrence.CoreLaws :=
  let old := featureRepairedPartIICore
  ⟨old.d2,old.d3,old.d5,old.d6,old.a1,old.a2,old.a3,old.a4,old.a5⟩

theorem unqualifiedBodyOccurrenceII11AndII11c :
    (∃ j x, unqualifiedBodyOccurrence.primaryIdeaFor j (3 : Nat) ∧
      featureConceptualEdgeBase.Exists (unqualifiedBodyOccurrence.ideaMode j) ∧
      featureConceptualEdgeBase.ideatum j = .existence x ∧
      featureConceptualEdgeBase.FiniteDeterminate x) ∧
    unqualifiedBodyOccurrence.partOfInfiniteIntellect (3 : Nat) ∧
    (∀ i h, unqualifiedBodyOccurrence.divineIdeaQuaMind i h ↔
      unqualifiedBodyOccurrence.perceivesOccurrenceIdea h i) := by
  let F := featureJointThroughII13.model
  exact ⟨EthicaPartII.Extended.II11 F.toThroughII.I F.toThroughII.II F.humanOrigin
    F.constitution (3 : Nat) rfl trivial,rfl,fun _ _ => Iff.rfl⟩

theorem unqualifiedBodyOccurrenceII09c :
    ∃ i p, unqualifiedBodyOccurrence.occurrenceRepresentedBy i (4 : Nat) false ∧
      featureConceptualEdgeBase.FiniteDeterminate (unqualifiedBodyOccurrence.ideaMode i) ∧
      featureConceptualEdgeBase.InGod (0 : Nat) (unqualifiedBodyOccurrence.ideaMode i) ∧
      unqualifiedBodyOccurrence.ideaConnection (Sum.inl 4) i ∧
      featureConceptualEdgeBase.ideatum p = .existence (4 : Nat) ∧
      featureConceptualEdgeBase.causes (unqualifiedBodyOccurrence.ideaMode p)
        (.existence (unqualifiedBodyOccurrence.ideaMode i)) :=
  featureJointThroughII13.model.II09cFinite (0 : Nat) (4 : Nat) (mixedGodAt (O := Bool))
    (taggedFinite 4 (by decide)) false rfl (Sum.inl 4) rfl

theorem compositeII12SameObjectCausalityDoesNotGivePerception :
    unqualifiedBodyOccurrence.primaryIdeaFor (Sum.inl 4) (3 : Nat) ∧
    unqualifiedBodyOccurrence.objectOccurrence (4 : Nat) false ∧
    ¬ (∃ i, unqualifiedBodyOccurrence.occurrenceRepresentedBy i (4 : Nat) false ∧
      unqualifiedBodyOccurrence.perceivesOccurrenceIdea (3 : Nat) i) ∧
    ¬ EthicaPartII.MindPartBridges unqualifiedBodyOccurrence := by
  have primary : unqualifiedBodyOccurrence.primaryIdeaFor (Sum.inl 4) (3 : Nat) := ⟨rfl,rfl⟩
  refine ⟨primary,rfl,?_,?_⟩
  · rintro ⟨i,rep,perceived⟩
    have eq : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
    exact perceived.2 ⟨eq,rfl⟩
  · intro B
    obtain ⟨i,p,rep,_,_,edge,tag,cause⟩ := unqualifiedBodyOccurrenceII09c
    have eq : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
    exact (B.b12SameObjectPredecessorFixesMindQualification
      (3 : Nat) (4 : Nat) false i (Sum.inl 4) p primary rfl rep edge tag cause).2 ⟨eq,rfl⟩

/-- Use the direct-to-primary field only for uniqueness once the
    primary token and its body have already been fixed. -/
theorem compositeII13DirectUniquenessViaFixedPrimary :
    ∀ x, featureConceptualEdgeEpisode.directMindObject (3 : Nat) x → x = (4 : Nat) := by
  apply featureConceptualEdgeEpisode.II13DirectUniquenessFromUniquePrimary (3 : Nat) (4 : Nat)
    (Sum.inl 4) rfl (fun _ primary => primary.1)
  intro x direct
  obtain ⟨i,primary,tag,_⟩ := featureJointMindBody.b13DirectObjectHasFiniteConstitutiveIdea
    (3 : Nat) x direct
  exact ⟨i,primary,tag⟩

/-- No change to the primary idea, its finite actual body, or
    perception; add exactly one independently assigned direct target. -/
def twoDirectBodies : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { featureConceptualEdgeEpisode with
    directMindObject := fun h x => featureConceptualEdgeEpisode.directMindObject h x ∨
      (h = (3 : Nat) ∧ x = (8 : Nat)) }

theorem twoDirectBodiesCore : twoDirectBodies.CoreLaws :=
  let old := featureRepairedPartIICore
  ⟨old.d2,old.d3,old.d5,old.d6,old.a1,old.a2,old.a3,old.a4,old.a5⟩

theorem twoDirectBodiesII12Witness :
    ∃ j x, twoDirectBodies.primaryIdeaFor j (3 : Nat) ∧
      featureConceptualEdgeBase.Exists (twoDirectBodies.ideaMode j) ∧
      featureConceptualEdgeBase.ideatum j = .existence x ∧
      featureConceptualEdgeBase.FiniteDeterminate x ∧
      ∀ o, twoDirectBodies.objectOccurrence x o →
        ∃ i, twoDirectBodies.occurrenceRepresentedBy i x o ∧
          featureConceptualEdgeBase.Exists (twoDirectBodies.ideaMode i) ∧
          featureConceptualEdgeBase.InGod (0 : Nat) (twoDirectBodies.ideaMode i) ∧
          twoDirectBodies.divineIdeaQuaMind i (3 : Nat) ∧
          twoDirectBodies.perceivesOccurrenceIdea (3 : Nat) i :=
  featureJointThroughII13.model.II12 (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))

theorem compositeII13ExtraDirectBodyNeedsPrimaryLink :
    twoDirectBodies.directMindObject (3 : Nat) (4 : Nat) ∧
    twoDirectBodies.directMindObject (3 : Nat) (8 : Nat) ∧
    twoDirectBodies.Body (8 : Nat) ∧
    (∃ y, featureConceptualEdgeBase.EffectFollowsFromNature (8 : Nat) y) ∧
    ¬ (∃ i, twoDirectBodies.primaryIdeaFor i (3 : Nat) ∧
      featureConceptualEdgeBase.ideatum i = .existence (8 : Nat)) ∧
    ¬ EthicaPartII.MindBodyBridges twoDirectBodies := by
  have db8 : twoDirectBodies.directMindObject (3 : Nat) (8 : Nat) := .inr ⟨rfl,rfl⟩
  have no : ¬ ∃ i, twoDirectBodies.primaryIdeaFor i (3 : Nat) ∧
      featureConceptualEdgeBase.ideatum i = .existence (8 : Nat) := by
    rintro ⟨i,primary,tag⟩
    have fixed : i = (Sum.inl 4 : IdeaCoordinate) := primary.1
    subst i
    exact (by decide : (4 : Nat) ≠ 8) (EthicaTarget.existence.inj tag)
  exact ⟨.inl ⟨rfl,rfl⟩,db8,compositeBodyAt 8 (by decide) rfl,compositePartI36 (8 : Nat) trivial,no,
    fun B => by
      obtain ⟨i,primary,tag,_⟩ := B.b13DirectObjectHasFiniteConstitutiveIdea (3 : Nat) (8 : Nat) db8
      exact no ⟨i,primary,tag⟩⟩

/-- Only the independent composition predicate changes. In particular
    body 4, its sensation and its unique primary idea do not change. -/
def withoutHumanComposition : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { featureConceptualEdgeEpisode with humanComposedOf := fun _ _ _ => False }

theorem withoutHumanCompositionCore : withoutHumanComposition.CoreLaws :=
  let old := featureRepairedPartIICore
  ⟨old.d2,old.d3,old.d5,old.d6,old.a1,old.a2,old.a3,old.a4,old.a5⟩

theorem withoutHumanCompositionII13 :
    ∃ b j, withoutHumanComposition.Body b ∧ featureConceptualEdgeBase.FiniteDeterminate b ∧
      withoutHumanComposition.primaryIdeaFor j (3 : Nat) ∧
      featureConceptualEdgeBase.ideatum j = .existence b ∧
      withoutHumanComposition.directMindObject (3 : Nat) b ∧
      (∀ x, withoutHumanComposition.directMindObject (3 : Nat) x → x = b) ∧
      (∀ o, withoutHumanComposition.objectOccurrence b o →
        ∃ i, withoutHumanComposition.occurrenceRepresentedBy i b o ∧
          featureConceptualEdgeBase.Exists (withoutHumanComposition.ideaMode i) ∧
          withoutHumanComposition.divineIdeaQuaMind i (3 : Nat) ∧
          withoutHumanComposition.perceivesOccurrenceIdea (3 : Nat) i) :=
  featureJointThroughII13.model.II13 (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))

theorem compositeII13cSensedPairDoesNotGiveIndependentComposition :
    (∃ b j a, withoutHumanComposition.Body b ∧ featureConceptualEdgeBase.Exists b ∧
      withoutHumanComposition.sensedAffection (3 : Nat) b a ∧
      withoutHumanComposition.primaryIdeaFor j (3 : Nat) ∧
      featureConceptualEdgeBase.ideatum j = .existence b) ∧
    (∃ b j a, featureConceptualEdgeEpisode.humanComposedOf (3 : Nat) b j ∧
      featureConceptualEdgeBase.Exists b ∧ featureConceptualEdgeEpisode.sensedAffection (3 : Nat) b a) ∧
    ¬ (∃ b j a, withoutHumanComposition.humanComposedOf (3 : Nat) b j ∧
      featureConceptualEdgeBase.Exists b ∧ withoutHumanComposition.sensedAffection (3 : Nat) b a) ∧
    ¬ EthicaPartII.MindBodyBridges withoutHumanComposition := by
  let F := featureJointThroughII13.model
  have god := mixedGodAt (O := Bool)
  refine ⟨F.II13cSensedConstitutivePair (3 : Nat) (0 : Nat) rfl trivial god,?_,?_,?_⟩
  · exact EthicaPartII.Extended.II13c F.toThroughII.I F.toThroughII.II
      F.humanOrigin F.constitution F.partInIntellect F.finiteIdeas F.occurrences
      F.bodilyComposition (3 : Nat) (0 : Nat) rfl trivial god
  · rintro ⟨_,_,_,no,_,_⟩
    exact no
  · intro B
    exact B.b13cPrimaryIdeaAndSensedBodyConstituteHuman (3 : Nat) (4 : Nat)
      (Sum.inl 4) (4 : Nat) rfl ⟨rfl,rfl,.inl rfl⟩ featureOwnBody ⟨rfl,rfl⟩ rfl

theorem compositeII15OrderedDistinctIdeasBeforePartRelation :
    AtLeast IdeaCoordinate 2 (fun i => ∃ p,
      compositeParts.bodyPartOf p (4 : Nat) ∧ featureConceptualEdgeBase.ideatum i = .existence p ∧
      featureConceptualEdgeEpisode.ideaConnection i (Sum.inl 4) ∧
      ∃ e root, featureConceptualEdgeBase.ideatum e = .essence p ∧
        featureConceptualEdgeEpisode.objectiveIncludedIn e root ∧
        featureConceptualEdgeEpisode.ideaRepresentsTemporalExistence e p) := by
  obtain ⟨parts,ideas,each,_,inj⟩ := featureJointThroughII13.model.II15OrderedPartsBeforeMereology
    featureJointContainment compositeMotion compositeParts compositeBodyPostulates compositeIdeaParts
    (3 : Nat) (0 : Nat) (4 : Nat) (Sum.inl 4) rfl (mixedGodAt (O := Bool)) featureOwnBody ⟨rfl,rfl⟩ rfl
  exact ⟨ideas,fun a => ⟨parts a,each a⟩,inj⟩

/-- Keep one actual proper part, without assigning the relation to
    the other ordered idea or changing any body, cause or idea tag. -/
def restrainedIdeaPart (i j : IdeaCoordinate) : Prop :=
  compositeIdeaParts.ideaProperPartOf i j ∧ i = Sum.inl 112

theorem compositeII15All108InputsBeforeMereology :
    compositeParts.bodyPartOf (108 : Nat) (4 : Nat) ∧
    (108 : Nat) ≠ 4 ∧
    featureConceptualEdgeBase.ideatum (Sum.inr 108) = .essence (108 : Nat) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 108) = .existence (108 : Nat) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 4) = .existence (4 : Nat) ∧
    featureConceptualEdgeEpisode.objectiveIncludedIn (Sum.inr 108) (Sum.inl 0) ∧
    featureConceptualEdgeEpisode.ideaRepresentsTemporalExistence (Sum.inr 108) (108 : Nat) ∧
    featureConceptualEdgeEpisode.ideaConnection (Sum.inl 108) (Sum.inl 4) := by
  have bodyPart : compositeParts.bodyPartOf (108 : Nat) (4 : Nat) := ⟨rfl,.inl rfl⟩
  have cause := compositeIdeaParts.b15PartExertsConstitutiveCause (4 : Nat) (108 : Nat)
    featureOwnBody bodyPart trivial
  have edge := (EthicaPartII.Extended.II07Tagged featureExtendedI featureJointThroughII.II
    (108 : Nat) (.existence (4 : Nat)) (Sum.inl 108) (Sum.inl 4) rfl rfl).mp cause
  exact ⟨bodyPart,by decide,rfl,rfl,rfl,⟨⟨108,rfl⟩,rfl⟩,rfl,edge⟩

theorem compositeII15OrderedFamilyWithOnlyOneProperPart :
    restrainedIdeaPart (Sum.inl 112) (Sum.inl 4) ∧
    ¬ restrainedIdeaPart (Sum.inl 108) (Sum.inl 4) ∧
    ¬ AtLeast IdeaCoordinate 2 (fun i => restrainedIdeaPart i (Sum.inl 4)) := by
  have bodyPart : compositeParts.bodyPartOf (112 : Nat) (4 : Nat) := ⟨rfl,.inr (.inl rfl)⟩
  have cause := compositeIdeaParts.b15PartExertsConstitutiveCause (4 : Nat) (112 : Nat)
    featureOwnBody bodyPart trivial
  have edge := (EthicaPartII.Extended.II07Tagged featureExtendedI featureJointThroughII.II
    (112 : Nat) (.existence (4 : Nat)) (Sum.inl 112) (Sum.inl 4) rfl rfl).mp cause
  refine ⟨⟨compositeIdeaParts.b15ContainmentAndConstitutiveOrderAreMereological
    (4 : Nat) (112 : Nat) (Sum.inl 0) (Sum.inr 112) (Sum.inl 112) (Sum.inl 4)
    bodyPart (by change (112 : Nat) ≠ 4; decide) rfl rfl rfl ⟨⟨112,rfl⟩,rfl⟩ rfl edge,rfl⟩,
    fun part => (by decide : (108 : Nat) ≠ 112) (Sum.inl.inj part.2),?_⟩
  rintro ⟨f,member,inj⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 ((member 0).2.trans (member 1).2.symm))

private def actualTwoContributors (a : Fin 2) : Nat := 108 + 12 * a.val
private theorem actualTwoContributorsInj (a c : Fin 2) (heq : actualTwoContributors a = actualTwoContributors c) :
    a = c := by
  apply Fin.ext
  unfold actualTwoContributors at heq
  omega

private theorem actualTwoContributorsHits (a : Fin 2) :
    featureConceptualEdgeEpisode.Body (actualTwoContributors a) ∧
    actualTwoContributors a ≠ (4 : Nat) ∧
    compositeMotion.jointlyDeterminesEffect (4 : Nat) (actualTwoContributors a) (compositeTwoOps a) := by
  have lt := a.isLt
  by_cases z : a.val = 0
  · have eq : a = (0 : Fin 2) := Fin.ext z
    subst a
    exact ⟨compositeBodyAt 108 (by decide) rfl,by decide,⟨rfl,.inl ⟨rfl,rfl⟩⟩⟩
  · have eq : a = (1 : Fin 2) := Fin.ext (by omega)
    subst a
    exact ⟨compositeBodyAt 120 (by decide) rfl,by decide,⟨rfl,.inr ⟨rfl,rfl⟩⟩⟩

theorem compositeII16c1TwoActualContributorsWithoutGlobalDiversity :
    AtLeast Nat 2 (fun e => e ≠ 4 ∧ ∃ o i,
      featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) o ∧
      featureConceptualEdgeBase.Exists (featureConceptualEdgeEpisode.ideaMode i) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧
      compositeAffection.ideaInvolvesBodyNature i (4 : Nat) ∧
      compositeAffection.ideaInvolvesBodyNature i e) :=
  compositeC.II16c1AlongActualContributorFamily compositeAffectionLayer (3 : Nat) (0 : Nat)
    (4 : Nat) rfl trivial (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩
    actualTwoContributors compositeTwoOps actualTwoContributorsHits actualTwoContributorsInj

theorem compositeII16c1ActualOperationsDoNotIndexDistinctPercepts :
    ¬ ∃ f : Fin 2 → IdeaCoordinate,
      (∀ a, featureConceptualEdgeEpisode.occurrenceRepresentedBy (f a) (4 : Nat) (compositeTwoOps a)) ∧
      (∀ a c, f a = f c → a = c) := by
  rintro ⟨f,rep,inj⟩
  have h0 : f 0 = (Sum.inl 8 : IdeaCoordinate) := (rep 0).1
  have h1 : f 1 = (Sum.inl 8 : IdeaCoordinate) := (rep 1).1
  exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 (h0.trans h1.symm))

theorem compositeII16c2ExactJointEpisodeFiberForIdea8 (b e : Nat) :
    compositeC.CorrelatesObservedEpisode compositeAffectionLayer (3 : Nat) (Sum.inl 8) b e ↔
      b = (4 : Nat) ∧ (e = (108 : Nat) ∨ e = (120 : Nat)) := by
  constructor
  · rintro ⟨o,joint,_,_,_⟩
    refine ⟨joint.1,?_⟩
    rcases joint.2 with l | r
    · exact .inl l.1
    · exact .inr r.1
  · rintro ⟨rfl,he⟩
    rcases he with rfl | rfl
    · obtain ⟨i,hit,_,_⟩ := compositeC.II16ObservedEpisodeWithBothNatures compositeAffectionLayer
        (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) rfl trivial (mixedGodAt (O := Bool))
        ⟨rfl,rfl⟩ (compositeBodyAt 108 (by decide) rfl) false ⟨rfl,.inl ⟨rfl,rfl⟩⟩
      obtain ⟨o,joint,rep,live,seen⟩ := hit
      have hi : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
      subst i
      exact ⟨o,joint,rep,live,seen⟩
    · obtain ⟨i,hit,_,_⟩ := compositeC.II16ObservedEpisodeWithBothNatures compositeAffectionLayer
        (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) rfl trivial (mixedGodAt (O := Bool))
        ⟨rfl,rfl⟩ (compositeBodyAt 120 (by decide) rfl) true ⟨rfl,.inr ⟨rfl,rfl⟩⟩
      obtain ⟨o,joint,rep,live,seen⟩ := hit
      have hi : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
      subst i
      exact ⟨o,joint,rep,live,seen⟩

theorem compositeII16c2OwnCoordinateIdentifiedNotDirectlyKnown :
    (∀ b e : Nat, compositeC.CorrelatesObservedEpisode compositeAffectionLayer
      (3 : Nat) (Sum.inl 8) b e → b = 4) ∧
    (∃ e f : Nat, e ≠ f ∧ compositeC.CorrelatesObservedEpisode compositeAffectionLayer
      (3 : Nat) (Sum.inl 8) (4 : Nat) e ∧ compositeC.CorrelatesObservedEpisode compositeAffectionLayer
      (3 : Nat) (Sum.inl 8) (4 : Nat) f) ∧
    ¬ compositeOwnBodyKnowledge.directBodyKnowledge (3 : Nat) (4 : Nat) := by
  exact ⟨fun b e h => ((compositeII16c2ExactJointEpisodeFiberForIdea8 b e).mp h).1,
    ⟨108,120,by decide,(compositeII16c2ExactJointEpisodeFiberForIdea8 4 108).mpr ⟨rfl,.inl rfl⟩,
      (compositeII16c2ExactJointEpisodeFiberForIdea8 4 120).mpr ⟨rfl,.inr rfl⟩⟩,
    compositeActualPresenceMediated.2.1⟩

def timedBlock (h e : Nat) (t : Bool) : Prop := h = 3 ∧ e = 120 ∧ t = true

def markedBlockingImagination : ImaginationVocabulary compositeParts :=
  { compositeImagination with blocksPresence := timedBlock }

def excludingBlockingImagination : ImaginationVocabulary compositeParts :=
  { markedBlockingImagination with
    presentsAsHere := fun h e i t => compositeImagination.presentsAsHere h e i t ∧ ¬ timedBlock h e t }

theorem markedBlockingSatisfiesII17Bridges :
    ImaginationBridges compositeParts markedBlockingImagination compositeAffection := by
  refine ⟨compositeReplayBridges.b17OccurringAffectionUsesJointNature,?_,
    compositeReplayBridges.b17RepeatedSurfaceReplayRestoresTheSameKindOfAffection⟩
  intro h b e o i t own affected _ seen rep nature
  exact compositeReplayBridges.b17UnblockedInvolvingPerceptPresentsAsHere
    h b e o i t own affected (fun x => x) seen rep nature

theorem excludingBlockingSatisfiesII17Bridges :
    ImaginationBridges compositeParts excludingBlockingImagination compositeAffection := by
  refine ⟨compositeReplayBridges.b17OccurringAffectionUsesJointNature,?_,
    compositeReplayBridges.b17RepeatedSurfaceReplayRestoresTheSameKindOfAffection⟩
  intro h b e o i t own affected unblocked seen rep nature
  exact ⟨compositeReplayBridges.b17UnblockedInvolvingPerceptPresentsAsHere
    h b e o i t own affected (fun x => x) seen rep nature,unblocked⟩

theorem compositeII17SameBlockMarkDifferentCessation :
    timedBlock (3 : Nat) (120 : Nat) (true : Bool) ∧
    ImaginesAt compositeParts markedBlockingImagination (3 : Nat) (120 : Nat) (true : Bool) ∧
    ¬ ImaginesAt compositeParts excludingBlockingImagination (3 : Nat) (120 : Nat) (true : Bool) ∧
    ImaginesAt compositeParts excludingBlockingImagination (3 : Nat) (120 : Nat) (false : Bool) := by
  have marked : timedBlock (3 : Nat) (120 : Nat) (true : Bool) := ⟨rfl,rfl,rfl⟩
  refine ⟨marked,compositeActualDelayedTraceAndAssociation.2.2.2.1,?_,?_⟩
  · rintro ⟨i,_,_,unblocked⟩
    exact unblocked marked
  · obtain ⟨i,_,_,perceives,presents⟩ := compositeC.II17 compositeAffectionLayer
      (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) rfl trivial (mixedGodAt (O := Bool))
      ⟨rfl,rfl⟩ (compositeBodyAt 120 (by decide) rfl) true false
      ⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩ (fun blocked => blocked)
    exact ⟨i,perceives,presents,fun block => Bool.noConfusion block.2.2⟩

theorem compositeII17TraceAndAbsenceUnchangedAtBlock :
    markedBlockingImagination.returnedFromTrace (4 : Nat) (120 : Nat) (true : Bool) ∧
    excludingBlockingImagination.returnedFromTrace (4 : Nat) (120 : Nat) (true : Bool) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (120 : Nat) ∧
    markedBlockingImagination.affectAt (4 : Nat) (120 : Nat) (true : Bool) (true : Bool) ∧
    excludingBlockingImagination.affectAt (4 : Nat) (120 : Nat) (true : Bool) (true : Bool) := by
  have trace : compositeImagination.returnedFromTrace (4 : Nat) (120 : Nat) (true : Bool) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have occurrence : compositeImagination.affectAt (4 : Nat) (120 : Nat) (true : Bool) (true : Bool) :=
    ⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inr (.inl trace.2.2.2)⟩
  exact ⟨trace,trace,compositeActualDelayedTraceAndAssociation.2.1,occurrence,occurrence⟩

theorem compositeII18PresentationAloneDoesNotIdentifyRecallStage :
    LearnedTogether compositeParts compositeImagination (4 : Nat) (120 : Nat) (108 : Nat) ∧
    compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) (false : Bool) ∧
    compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) (true : Bool) ∧
    ¬ compositeImagination.returnedFromTrace (4 : Nat) (120 : Nat) (false : Bool) ∧
    ¬ compositeImagination.remembersAt (3 : Nat) (108 : Nat) (false : Bool) ∧
    compositeImagination.returnedFromTrace (4 : Nat) (120 : Nat) (true : Bool) ∧
    compositeImagination.remembersAt (3 : Nat) (108 : Nat) (true : Bool) := by
  have learned : LearnedTogether compositeParts compositeImagination (4 : Nat) (120 : Nat) (108 : Nat) :=
    ⟨false,true,false,⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩,
      ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩⟩
  obtain ⟨i,rep,_,_,presents⟩ := compositeC.II17 compositeAffectionLayer
    (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) rfl trivial (mixedGodAt (O := Bool))
    ⟨rfl,rfl⟩ (compositeBodyAt 120 (by decide) rfl) true false
    ⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩ (fun blocked => blocked)
  have eq : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  subst i
  exact ⟨learned,presents,compositeActualFalsePresence.1,
    fun trace => Bool.noConfusion trace.2.2.1,
    fun recall => Bool.noConfusion recall.2.1,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
    compositeActualDelayedTraceAndAssociation.2.2.2.2⟩

theorem compositeII18SameLaterPerceptDoesNotReverseRecall :
    LearnedTogether compositeParts compositeImagination (4 : Nat) (108 : Nat) (120 : Nat) ∧
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) (Sum.inl 8) (true : Bool) ∧
    ¬ compositeImagination.returnedFromTrace (4 : Nat) (108 : Nat) (true : Bool) ∧
    ¬ compositeImagination.remembersAt (3 : Nat) (120 : Nat) (true : Bool) := by
  obtain ⟨both,_,_,_,_,_,_⟩ := compositeII18PresentationAloneDoesNotIdentifyRecallStage
  obtain ⟨t,o,p,a,b⟩ := both
  have trace : compositeParts.impressesTraceOf (112 : Nat) (108 : Nat) (120 : Nat) := ⟨rfl,rfl,rfl⟩
  obtain ⟨i,rep,_,_,presents⟩ := compositeC.II17 compositeAffectionLayer
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) rfl trivial (mixedGodAt (O := Bool))
    ⟨rfl,rfl⟩ (compositeBodyAt 108 (by decide) rfl) false true
    ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inr (.inr ⟨rfl,rfl,trace⟩)⟩
    (fun blocked => blocked)
  have eq : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  subst i
  exact ⟨⟨t,p,o,b,a⟩,presents,fun tr => (by decide : (108 : Nat) ≠ 120) tr.2.1,
    fun m => (by decide : (120 : Nat) ≠ 108) m.1⟩

def primaryIdeaAlsoPerceived : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { featureConceptualEdgeEpisode with
    divineIdeaQuaMind := fun i h => featureConceptualEdgeEpisode.divineIdeaQuaMind i h ∨
      (i = (Sum.inl 4 : IdeaCoordinate) ∧ h = (3 : Nat))
    perceivesOccurrenceIdea := fun h i => featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∨
      (i = (Sum.inl 4 : IdeaCoordinate) ∧ h = (3 : Nat)) }

theorem primaryIdeaAlsoPerceivedCore : primaryIdeaAlsoPerceived.CoreLaws :=
  let old := featureRepairedPartIICore
  ⟨old.d2,old.d3,old.d5,old.d6,old.a1,old.a2,old.a3,old.a4,old.a5⟩

theorem compositeII19RenewalAndQualificationCanCoexist :
    primaryIdeaAlsoPerceived.primaryIdeaFor (Sum.inl 4) (3 : Nat) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 4) = .existence (4 : Nat) ∧
    (∀ i h, primaryIdeaAlsoPerceived.divineIdeaQuaMind i h ↔ primaryIdeaAlsoPerceived.perceivesOccurrenceIdea h i) ∧
    primaryIdeaAlsoPerceived.divineIdeaQuaMind (Sum.inl 4) (3 : Nat) ∧
    (∀ p : Nat, (p = 108 ∨ p = 112) →
      compositeParts.continuouslyDependsForRenewal (4 : Nat) p ∧
      featureConceptualEdgeBase.ideatum (Sum.inl p) = .existence p ∧
      featureConceptualEdgeBase.causes p (.existence (4 : Nat)) ∧
      primaryIdeaAlsoPerceived.ideaConnection (Sum.inl p) (Sum.inl 4)) ∧
    (∃ j, primaryIdeaAlsoPerceived.primaryIdeaFor j (3 : Nat) ∧
      featureConceptualEdgeBase.ideatum j = .existence (4 : Nat) ∧
      primaryIdeaAlsoPerceived.perceivesOccurrenceIdea (3 : Nat) j) := by
  have q : primaryIdeaAlsoPerceived.divineIdeaQuaMind (Sum.inl 4) (3 : Nat) := .inr ⟨rfl,rfl⟩
  refine ⟨⟨rfl,rfl⟩,rfl,fun _ _ => Iff.rfl,q,?_,⟨Sum.inl 4,⟨rfl,rfl⟩,rfl,.inr ⟨rfl,rfl⟩⟩⟩
  intro p relevant
  have part : compositeParts.bodyPartOf p (4 : Nat) :=
    ⟨rfl,relevant.elim Or.inl (fun hp => .inr (.inl hp))⟩
  have cause := compositeIdeaParts.b15PartExertsConstitutiveCause (4 : Nat) p featureOwnBody part trivial
  have edge := (EthicaPartII.Extended.II07Tagged featureExtendedI featureJointThroughII.II
    p (.existence (4 : Nat)) (Sum.inl p) (Sum.inl 4) rfl rfl).mp cause
  exact ⟨⟨rfl,relevant⟩,rfl,cause,edge⟩

theorem compositeII19ExactRenewalExclusionFailsForLinked108 :
    ¬ (∀ i, primaryIdeaAlsoPerceived.primaryIdeaFor (Sum.inl 4) (3 : Nat) →
      featureConceptualEdgeBase.ideatum (Sum.inl 4) = .existence (4 : Nat) →
      compositeParts.continuouslyDependsForRenewal (4 : Nat) (108 : Nat) →
      featureConceptualEdgeBase.ideatum i = .existence (108 : Nat) →
      primaryIdeaAlsoPerceived.ideaConnection i (Sum.inl 4) →
      ¬ primaryIdeaAlsoPerceived.divineIdeaQuaMind (Sum.inl 4) (3 : Nat)) := by
  intro exclude
  obtain ⟨primary,tag,_,qua,both,_⟩ := compositeII19RenewalAndQualificationCanCoexist
  obtain ⟨renew,tag108,_,edge⟩ := both (108 : Nat) (.inl rfl)
  exact exclude (Sum.inl 108) primary tag renew tag108 edge qua

theorem compositeII19MediatedObservationSurvivesPrimaryPerception :
    primaryIdeaAlsoPerceived.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    compositeAffection.ideaInvolvesBodyNature (Sum.inl 8) (4 : Nat) ∧
    ¬ compositeOwnBodyKnowledge.directBodyKnowledge (3 : Nat) (4 : Nat) :=
  ⟨.inl compositeActualAffectionBothBodies.2.2,compositeActualAffectionBothBodies.1,
    compositeActualPresenceMediated.2.1⟩


theorem compositeII20ExactReflectiveFormalCause (p : IdeaCoordinate) :
    featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode p)
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 223))) ↔
    p = (Sum.inl 224 : IdeaCoordinate) := by
  have forward (i : IdeaCoordinate) (h : featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode i)
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 223)))) :
      i = (Sum.inl 224 : IdeaCoordinate) := by
    have edge := compositeFormalExistenceOnly (occurrenceMode i) (Sum.inl 223) h
    rcases (featureExistenceCauseIff _ _).mp edge with zero | finite
    · exact ((occurrenceIdeaHasThoughtAttribute i).1 zero).elim
    · apply occurrenceModeInjective
      exact finite.2
  constructor
  · exact forward p
  · intro eq
    obtain ⟨i,cause⟩ := compositeActualII20ReflectsPrimaryFormalMode.2.2.1
    have agree := eq.trans (forward i cause).symm
    exact agree.symm ▸ cause

theorem compositeII20RepresentedModeIsNotImmediateReflectiveCause :
    featureConceptualEdgeBase.ideatum (Sum.inl 223) = .existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4)) ∧
    ¬ featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4))
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 223))) :=
  ⟨compositeActualII20ReflectsPrimaryFormalMode.1,fun h =>
    (by decide : (4 : Nat) ≠ 224)
      (Sum.inl.inj ((compositeII20ExactReflectiveFormalCause (Sum.inl 4)).mp h))⟩

theorem compositeII20SameAttributeButDistinctFiniteCauses :
    (∃ a, featureConceptualEdgeBase.thoughtAttribute a ∧
      featureJointThroughII.explanation.explains (0 : Nat) (.asAttribute a)
        (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4)) ∧
      featureJointThroughII.explanation.explains (0 : Nat) (.asAttribute a)
        (featureConceptualEdgeEpisode.ideaMode (Sum.inl 223))) ∧
    featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode (Sum.inl 6))
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4))) ∧
    featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode (Sum.inl 224))
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 223))) ∧
    ¬ ∃ p : IdeaCoordinate,
      featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode p)
        (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4))) ∧
      featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode p)
        (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 223))) := by
  obtain ⟨i,a,tag,_,_,thought,first,second,_⟩ := compositeC.II20ForChosenBody compositeReflection
    (3 : Nat) (0 : Nat) (4 : Nat) (Sum.inl 4) rfl (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩ rfl
    (taggedFinite 4 (by decide))
  have same := existenceTag i 223 tag
  subst i
  refine ⟨⟨a,thought,first,second⟩,.inl (.inl (.inr ⟨by decide,rfl⟩)),
    (compositeII20ExactReflectiveFormalCause (.inl 224)).mpr rfl,?_⟩
  rintro ⟨p,hP,hR⟩
  have code := (compositeII20ExactReflectiveFormalCause p).mp hR
  subst p
  have edge := compositeFormalExistenceOnly (occurrenceMode (Sum.inl 224)) (Sum.inl 4) hP
  rcases (featureExistenceCauseIff _ _).mp edge with zero | finite
  · exact ((occurrenceIdeaHasThoughtAttribute (Sum.inl 224)).1 zero).elim
  · exact (by decide : occurrenceMode (Sum.inl 224) ≠ occurrenceNext (occurrenceMode (Sum.inl 4))) finite.2


def bodilyOnlyUnion (i : IdeaCoordinate) (x : Nat) : Prop :=
  compositeReflectionLinks.unionOfIdeaAndThing i x ∧ featureConceptualEdgeEpisode.Body x

theorem bodilyOnlyUnionSupportsFirst :
    ∀ h b j, featureConceptualEdgeEpisode.primaryIdeaFor j h →
      featureConceptualEdgeEpisode.directMindObject h b →
      featureConceptualEdgeBase.ideatum j = .existence b →
      featureConceptualEdgeBase.FiniteDeterminate b →
      (∀ o, featureConceptualEdgeEpisode.objectOccurrence b o →
        PerceivesBodilyOperation (N := featureConceptualEdgeEpisode) h b o) →
      bodilyOnlyUnion j b := by
  intro h b j primary own tag finite perceives
  have eq : b = (4 : Nat) := own.2
  exact ⟨compositeReflectionLinks.b21ActualObjectAndPerceptionSupportFirstUnion
    h b j primary own tag finite perceives,eq.symm ▸ featureOwnBody⟩

theorem compositeII21BodilyFirstUnionNeedNotExtendToReflection :
    bodilyOnlyUnion (Sum.inl 4) (4 : Nat) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 223) = .existence (223 : Nat) ∧
    featureConceptualEdgeBase.Exists (featureConceptualEdgeEpisode.ideaMode (Sum.inl 223)) ∧
    ¬ bodilyOnlyUnion (Sum.inl 223) (223 : Nat) := by
  have first := compositeActualII21DistinctReflection.1
  have reflected := compositeActualII21DistinctReflection.2.1
  refine ⟨⟨first,featureOwnBody⟩,reflected.1,reflected.2,?_⟩
  rintro ⟨_,body⟩
  obtain ⟨_,g,a,_,_,extension,assigned,_⟩ := body
  have a1 : a = (1 : Nat) := extension
  have a2 : a = (2 : Nat) := assigned.2
  exact (by decide : (1 : Nat) ≠ 2) (a1.symm.trans a2)

theorem compositeII21TagActualUnionNeedsNoTransferFromFirst :
    compositeReflectionLinks.unionOfIdeaAndThing (Sum.inl 223)
      (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4)) :=
  II21TagAndActualSufficeForReflectionUnion featureConceptualEdgeEpisode
    compositeReflectionLinks.unionOfIdeaAndThing (fun _ _ => Iff.rfl)
    (Sum.inl 223) (Sum.inl 4) compositeActualII20ReflectsPrimaryFormalMode.1 trivial


def withoutMetaPercept : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { featureConceptualEdgeEpisode with
    divineIdeaQuaMind := fun i h => featureConceptualEdgeEpisode.divineIdeaQuaMind i h ∧
      ¬ (i = (Sum.inl 219 : IdeaCoordinate) ∧ h = (3 : Nat))
    perceivesOccurrenceIdea := fun h i => featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
      ¬ (i = (Sum.inl 219 : IdeaCoordinate) ∧ h = (3 : Nat)) }

theorem withoutMetaPerceptCore : withoutMetaPercept.CoreLaws :=
  let old := featureRepairedPartIICore
  ⟨old.d2,old.d3,old.d5,old.d6,old.a1,old.a2,old.a3,old.a4,old.a5⟩

def withoutMetaPerceptReflection : ReflectiveBridges withoutMetaPercept where
  unionOfIdeaAndThing := compositeReflectionLinks.unionOfIdeaAndThing
  b20ComprehensiveThoughtSuppliesReflectiveCandidate :=
    compositeReflectionLinks.b20ComprehensiveThoughtSuppliesReflectiveCandidate
  b21ActualObjectAndPerceptionSupportFirstUnion := by
    intro h b j primary own tag finite every
    apply compositeReflectionLinks.b21ActualObjectAndPerceptionSupportFirstUnion h b j primary own tag finite
    intro o occurs
    obtain ⟨i,rep,seen⟩ := every o occurs
    exact ⟨i,rep,seen.1⟩
  b21PreservesSameUnionUnderOneLevelOfReflection :=
    compositeReflectionLinks.b21PreservesSameUnionUnderOneLevelOfReflection

theorem compositeII22FormalReflectionStillExistsWithoutMetaPercept :
    withoutMetaPercept.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 219) = .existence (withoutMetaPercept.ideaMode (Sum.inl 8)) ∧
    featureConceptualEdgeBase.FiniteDeterminate (withoutMetaPercept.ideaMode (Sum.inl 219)) ∧
    featureConceptualEdgeBase.InGod (0 : Nat) (withoutMetaPercept.ideaMode (Sum.inl 219)) ∧
    (∀ h i, withoutMetaPercept.divineIdeaQuaMind i h ↔ withoutMetaPercept.perceivesOccurrenceIdea h i) ∧
    ¬ withoutMetaPercept.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 219) := by
  obtain ⟨k,tag,finite,contained⟩ := compositeC.reflectionOfActualFiniteMode
    (0 : Nat) (mixedGodAt (O := Bool)) (Sum.inl 8) (taggedFinite 219 (by decide))
  have eq := existenceTag k 219 tag
  subst k
  exact ⟨⟨compositeActualII22ProperReflection.1,fun nope =>
    (by decide : (8 : Nat) ≠ 219) (Sum.inl.inj nope.1)⟩,tag,finite,contained,fun _ _ => Iff.rfl,
    fun see => see.2 ⟨rfl,rfl⟩⟩

theorem compositeII22SameSubjectScopeNeedsBridge :
    ¬ MetaperceptionBridges withoutMetaPercept withoutMetaPerceptReflection := by
  intro B
  have first := compositeActualII21DistinctReflection.1
  have second := compositeActualII21DistinctReflection.2.1
  have notEightEq : ¬ ((Sum.inl 8 : IdeaCoordinate) = Sum.inl 219 ∧ (3 : Nat) = 3) :=
    fun nope => (by decide : (8 : Nat) ≠ 219) (Sum.inl.inj nope.1)
  have originalQua : featureConceptualEdgeEpisode.divineIdeaQuaMind (Sum.inl 8) (3 : Nat) :=
    compositeActualII22ProperReflection.1
  have impossible := B.b22ReflectiveScopeIsSameSubject (3 : Nat) (4 : Nat) false
    (Sum.inl 4) (Sum.inl 223) (Sum.inl 8) (Sum.inl 219) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    first rfl second ⟨rfl,rfl⟩ ⟨originalQua,notEightEq⟩ rfl trivial
  exact impossible.2 ⟨rfl,rfl⟩

theorem withoutMetaPerceptHasActualReflectionForEveryPercept :
    ∀ h b o i, withoutMetaPercept.directMindObject h b →
      withoutMetaPercept.occurrenceRepresentedBy i b o →
      withoutMetaPercept.perceivesOccurrenceIdea h i →
      ∃ k, featureConceptualEdgeBase.ideatum k = .existence (withoutMetaPercept.ideaMode i) ∧
        featureConceptualEdgeBase.Exists (withoutMetaPercept.ideaMode k) := by
  intro h b o i own rep seen
  exact compositeMeta.b22AffectionPerceptHasActualReflectiveIdea h b o i own rep seen.1


theorem compositeII23BothActualOperationsHaveReflectedSelfWitness :
    (∀ o, compositeC.HasOwnReflectedAffection compositeAffectionLayer (3 : Nat) (4 : Nat) o) ∧
    compositeSelfKnowledge.knowsSelf (3 : Nat) ∧
    ¬ compositeSelfKnowledge.directSelfKnowledge (3 : Nat) := by
  have witness : ∀ o, compositeC.HasOwnReflectedAffection compositeAffectionLayer (3 : Nat) (4 : Nat) o := by
    intro o
    cases o
    · exact compositeC.II23OwnReflectedAffectionWitness compositeAffectionLayer compositeReflection
        compositeMeta (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat)
        rfl trivial (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩ false ⟨rfl,.inl ⟨rfl,rfl⟩⟩ rfl
    · exact compositeC.II23OwnReflectedAffectionWitness compositeAffectionLayer compositeReflection
        compositeMeta (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat)
        rfl trivial (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩ true ⟨rfl,.inr ⟨rfl,rfl⟩⟩ rfl
  obtain ⟨i,k,_,rep,seen,nature,tag,seenK⟩ := witness false
  exact ⟨witness,⟨(4 : Nat),false,i,k,⟨rfl,rfl⟩,rep,seen,nature,tag,seenK⟩,
    compositeActualII23MediatedSelf.2⟩

theorem compositeII23SamePairForEitherOperation (o : Bool) (i k : IdeaCoordinate)
    (rep : featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) o)
    (tag : featureConceptualEdgeBase.ideatum k = .existence (featureConceptualEdgeEpisode.ideaMode i)) :
    i = (Sum.inl 8 : IdeaCoordinate) ∧ k = (Sum.inl 219 : IdeaCoordinate) := by
  have hi : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  subst i
  exact ⟨rfl,existenceTag k 219 tag⟩

theorem compositeII23NoOperationDecoderFromPerceptAndReflection :
    ¬ ∃ decode : IdeaCoordinate → IdeaCoordinate → Bool,
      ∀ o i k, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) o →
        featureConceptualEdgeBase.ideatum k = .existence (featureConceptualEdgeEpisode.ideaMode i) →
        featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i →
        featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) k →
        decode i k = o := by
  rintro ⟨decode,covers⟩
  have witness := compositeII23BothActualOperationsHaveReflectedSelfWitness.1
  obtain ⟨i,k,_,rep,seen,_,tag,seenK⟩ := witness false
  obtain ⟨j,l,_,rep',seen',_,tag',seenL⟩ := witness true
  have left := covers false i k rep tag seen seenK
  have right := covers true j l rep' tag' seen' seenL
  obtain ⟨ie,ke⟩ := compositeII23SamePairForEitherOperation false i k rep tag
  obtain ⟨je,le⟩ := compositeII23SamePairForEitherOperation true j l rep' tag'
  rw [ie,ke] at left
  rw [je,le] at right
  exact Bool.noConfusion (left.symm.trans right)

/-- Add access to the one required coordinate of part 108 while
leaving the list of required causes and all body histories untouched. -/
def historyWithOneRecoveredPart : ExplanationScope featureConceptualEdgeEpisode :=
  addOneExplanatoryCoordinate compositeHistory (Sum.inl 4) (109 : Nat)

theorem compositeII24SelectiveRepairOfPartHistory :
    AdequatelyExplains historyWithOneRecoveredPart (Sum.inl 4) (108 : Nat) ∧
    ¬ AdequatelyExplains historyWithOneRecoveredPart (Sum.inl 4) (112 : Nat) := by
  refine ⟨?_,?_⟩
  · apply singleRequiredCoordinateSuffices
    intro c required
    rcases required with left | impossible
    · exact left.2
    · exact False.elim ((by decide : (108 : Nat) ≠ 223) impossible.1)
  · have part : compositeParts.bodyPartOf (112 : Nat) (4 : Nat) := ⟨rfl,.inr (.inl rfl)⟩
    obtain ⟨c,required,missing⟩ := compositeActualII24II25Histories.1 (112 : Nat) part
    have hc : c = (113 : Nat) := required.elim And.right
      (fun impossible => ((by decide : (112 : Nat) ≠ 223) impossible.1).elim)
    exact missingOtherCoordinateSurvives compositeHistory (Sum.inl 4) (112 : Nat) (109 : Nat) c
      required missing (fun eq => (by decide : (113 : Nat) ≠ 109) (hc.symm.trans eq))

theorem compositeII24BodyReplacementSurvivesSelectiveHistoryRepair :
    (∃ (sub : Nat) (old new : BodyOrganization featureConceptualEdgeBase compositePartHistory.Role)
      (r : compositePartHistory.Role), compositePartHistory.nestedPartOf sub (108 : Nat) ∧
      old.occupant r = sub ∧ new.occupant r ≠ sub ∧
      Organization.SameForm old new) ∧
    AdequatelyExplains historyWithOneRecoveredPart (Sum.inl 4) (108 : Nat) := by
  obtain ⟨sub,old,new,r,nested,past,gone,kinds,ports⟩ :=
    compositePartHistory.b24NestedPartCanLeaveWithoutChangeOfComponentForm
      (4 : Nat) (108 : Nat) featureOwnBody ⟨rfl,.inl rfl⟩
  exact ⟨⟨sub,old,new,r,nested,past,gone,
    Organization.lemma4RolePreservingReplacement compositePartHistory.componentKind old new ⟨kinds,ports⟩⟩,
    compositeII24SelectiveRepairOfPartHistory.1⟩

theorem compositeII24NoMissing108CauseAfterSelectiveRepair :
    ¬ ∃ c : Nat, historyWithOneRecoveredPart.requiredToExplain (108 : Nat) c ∧
      ¬ historyWithOneRecoveredPart.availableInIdea (Sum.inl 4) c := by
  rintro ⟨c,required,absent⟩
  exact absent (compositeII24SelectiveRepairOfPartHistory.1 c required)

theorem compositeII24ActualPartPredecessorAndRepairCoexist :
    featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode (Sum.inl 109))
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 108))) ∧
    historyWithOneRecoveredPart.requiredToExplain (108 : Nat) (109 : Nat) ∧
    AdequatelyExplains historyWithOneRecoveredPart (Sum.inl 4) (108 : Nat) :=
  ⟨.inl (.inl (.inr ⟨by decide,rfl⟩)),.inl ⟨.inr (.inr (.inl rfl)),rfl⟩,
    compositeII24SelectiveRepairOfPartHistory.1⟩


def historyWithOneExternalRecovered : ExplanationScope featureConceptualEdgeEpisode :=
  addOneExplanatoryCoordinate compositeHistory (Sum.inl 8) (121 : Nat)

theorem compositeII25SamePerceptOneExternalExplanationRepaired :
    compositeAffection.ideaInvolvesBodyNature (Sum.inl 8) (108 : Nat) ∧
    compositeAffection.ideaInvolvesBodyNature (Sum.inl 8) (120 : Nat) ∧
    AdequatelyExplains historyWithOneExternalRecovered (Sum.inl 8) (120 : Nat) ∧
    ¬ AdequatelyExplains historyWithOneExternalRecovered (Sum.inl 8) (108 : Nat) := by
  let pos := compositeTwoDistinctExternalContributorsSamePercept
  refine ⟨pos.1,pos.2.1,?_,?_⟩
  · apply singleRequiredCoordinateSuffices
    intro c required
    rcases required with finite | impossible
    · exact finite.2
    · exact ((by decide : (120 : Nat) ≠ 223) impossible.1).elim
  · obtain ⟨c,required,missing⟩ :=
      (compositeC.II25ForAnyPercept compositeAffectionLayer compositeHistory compositeExternalHistory
        (4 : Nat) (108 : Nat) false (Sum.inl 8) ⟨rfl,.inl ⟨rfl,rfl⟩⟩ ⟨rfl,rfl⟩).2.1
    have hc : c = (109 : Nat) := required.elim And.right
      (fun impossible => ((by decide : (108 : Nat) ≠ 223) impossible.1).elim)
    exact missingOtherCoordinateSurvives compositeHistory (Sum.inl 8) (108 : Nat) (121 : Nat)
      c required missing (fun eq => (by decide : (109 : Nat) ≠ 121) (hc.symm.trans eq))

theorem compositeII25NoMissing120CauseAfterSelectiveRepair :
    ¬ ∃ c : Nat, historyWithOneExternalRecovered.requiredToExplain (120 : Nat) c ∧
      ¬ historyWithOneExternalRecovered.availableInIdea (Sum.inl 8) c := by
  rintro ⟨c,required,absent⟩
  exact absent (compositeII25SamePerceptOneExternalExplanationRepaired.2.2.1 c required)

theorem compositeII25ExternalCauseUnchangedInSelectiveRepair :
    compositeMotion.jointlyDeterminesEffect (4 : Nat) (120 : Nat) (true : Bool) ∧
    featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) (true : Bool) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 121) = .existence (121 : Nat) ∧
    featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode (Sum.inl 121))
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 120))) ∧
    ¬ featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 8) ∧
    AdequatelyExplains historyWithOneExternalRecovered (Sum.inl 8) (120 : Nat) := by
  refine ⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,⟨rfl,rfl⟩,rfl,.inl (.inl (.inr ⟨by decide,rfl⟩)),?_,
    compositeII25SamePerceptOneExternalExplanationRepaired.2.2.1⟩
  intro adequate
  rcases adequate (Sum.inr 99) trivial with contrad | bad
  · exact contrad.2 rfl
  · exact bad rfl


/-- The dated witness is unique here at the earlier date and named
operation, with no implication of current external presence. -/
theorem compositeII26ExactSourceForAbsent120 (s o : Bool) :
    (featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase s (120 : Nat) ∧
      compositeImagination.affectAt (4 : Nat) (120 : Nat) o s ∧
      featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) o) ↔
    s = false ∧ o = true := by
  constructor
  · rintro ⟨existsAt,aff,_⟩
    have s0 : s = false := by
      cases s
      · rfl
      · exact (compositeActualDelayedTraceAndAssociation.2.1 existsAt).elim
    have o1 : o = true := by
      rcases aff.1.2 with early | late
      · exact ((by decide : (120 : Nat) ≠ 108) early.1).elim
      · exact late.2
    exact ⟨s0,o1⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨.inl (.inr rfl),⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩,⟨rfl,rfl⟩⟩

theorem compositeII26DatedOperationHasNoWholeExistenceCause :
    compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) (true : Bool) ∧
    featureConceptualEdgeBase.causes (120 : Nat) (.operation (4 : Nat) true) ∧
    ¬ featureConceptualEdgeBase.causes (120 : Nat) (.existence (4 : Nat)) ∧
    AdequatelyExplains historyWithOneExternalRecovered (Sum.inl 8) (120 : Nat) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (120 : Nat) := by
  have present := compositeActualFalsePresence.1
  obtain ⟨o,was,edge,aff,rep⟩ := compositeDatedOperationHistory
    (3 : Nat) (4 : Nat) (120 : Nat) (Sum.inl 8) (true : Bool) ⟨rfl,rfl⟩ present
  have equalO := ((compositeII26ExactSourceForAbsent120 false o).mp ⟨was,aff,rep⟩).2
  subst o
  refine ⟨present,edge,?_,compositeII25SamePerceptOneExternalExplanationRepaired.2.2.1,
    compositeActualDelayedTraceAndAssociation.2.1⟩
  intro cause
  rcases cause with ((root | prior) | joint) | added
  · cases root
  · have bad : (120 : Nat) = 108 := prior.2
    cases bad
  · exact joint
  · rcases added.2 with a | a <;> cases a

theorem compositeII26cSameHistoricalPerceptBeforeAndAfterAccessRepair :
    compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) (true : Bool) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (120 : Nat) ∧
    ¬ AdequatelyExplains compositeHistory (Sum.inl 8) (120 : Nat) ∧
    AdequatelyExplains historyWithOneExternalRecovered (Sum.inl 8) (120 : Nat) := by
  have shown := compositeActualFalsePresence.1
  obtain ⟨c,needed,missing⟩ := compositeDatedOperationStillDoesNotGiveCompleteExternalExplanation
    3 4 120 (Sum.inl 8) true ⟨rfl,rfl⟩ shown
  exact ⟨shown,compositeActualDelayedTraceAndAssociation.2.1,
    fun all => missing (all c needed),
    compositeII25SamePerceptOneExternalExplanationRepaired.2.2.1⟩

def historyWithOwnBodyRecovered : ExplanationScope featureConceptualEdgeEpisode :=
  addOneExplanatoryCoordinate compositeHistory (Sum.inl 8) (6 : Nat)

theorem compositeII27SamePerceptOwnExplanationRepairedNotDirect :
    compositeAffection.ideaInvolvesBodyNature (Sum.inl 8) (4 : Nat) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    ¬ compositeOwnBodyKnowledge.directBodyKnowledge (3 : Nat) (4 : Nat) ∧
    ¬ AdequatelyExplains compositeHistory (Sum.inl 8) (4 : Nat) ∧
    AdequatelyExplains historyWithOwnBodyRecovered (Sum.inl 8) (4 : Nat) := by
  obtain ⟨c,need,miss⟩ := compositeActualII27II28LimitedExplanation.1
  refine ⟨compositeActualAffectionBothBodies.1,compositeActualAffectionBothBodies.2.2,
    compositeActualPresenceMediated.2.1,fun full => miss (full c need),?_⟩
  apply singleRequiredCoordinateSuffices
  intro d req
  rcases req with finite | impossible
  · exact finite.2
  · exact ((by decide : (4 : Nat) ≠ 223) impossible.1).elim

theorem compositeII27FormalPredecessorDoesNotForceExplanatoryGap :
    ¬ OwnBodyScopeBridges compositeAffection historyWithOwnBodyRecovered := by
  intro bridge
  let p := compositeTaggedActualExistenceOperation 6 (by decide)
  have causal : featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode p.state.val.1)
      (.existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4))) :=
    .inl (.inl (.inr ⟨by decide,rfl⟩))
  obtain ⟨c,need,miss⟩ := bridge.b27AlternativeBodyExplanationNotGivenInTheAffection
    (4 : Nat) (Sum.inl 8) (Sum.inl 4) p.state compositeActualAffectionBothBodies.1 rfl causal
  exact miss (compositeII27SamePerceptOwnExplanationRepairedNotDirect.2.2.2.2 c need)

def historyWithOwnAndOneExternalRecovered : ExplanationScope featureConceptualEdgeEpisode :=
  addOneExplanatoryCoordinate historyWithOwnBodyRecovered (Sum.inl 8) (121 : Nat)

def clarityWithOwnAndOneExternalRecovered : ClarityVocabulary historyWithOwnAndOneExternalRecovered where
  clearAndDistinctQuaMind h i :=
    featureConceptualEdgeEpisode.divineIdeaQuaMind i h ∧ ∀ x : Nat,
      compositeClarity.carriesConclusionAbout i x →
        AdequatelyExplains historyWithOwnAndOneExternalRecovered i x
  carriesConclusionAbout := compositeClarity.carriesConclusionAbout

theorem compositeII28DistinctPartStillLacksPremiseAfterOwnAndExternalRepair :
    compositeMotion.jointlyDeterminesEffect (4 : Nat) (120 : Nat) (true : Bool) ∧
    compositeParts.bodyPartOf (108 : Nat) (4 : Nat) ∧
    AdequatelyExplains historyWithOwnAndOneExternalRecovered (Sum.inl 8) (4 : Nat) ∧
    AdequatelyExplains historyWithOwnAndOneExternalRecovered (Sum.inl 8) (120 : Nat) ∧
    ConsequenceWithoutPremise historyWithOwnAndOneExternalRecovered
      clarityWithOwnAndOneExternalRecovered (Sum.inl 8) (108 : Nat) ∧
    ¬ clarityWithOwnAndOneExternalRecovered.clearAndDistinctQuaMind (3 : Nat) (Sum.inl 8) := by
  have rest := compositeII25ExternalCauseUnchangedInSelectiveRepair.1
  have own : AdequatelyExplains historyWithOwnAndOneExternalRecovered (Sum.inl 8) (4 : Nat) :=
    fun c need => .inl (compositeII27SamePerceptOwnExplanationRepairedNotDirect.2.2.2.2 c need)
  have ext : AdequatelyExplains historyWithOwnAndOneExternalRecovered (Sum.inl 8) (120 : Nat) := by
    intro c need
    rcases need with finite | impossible
    · exact .inr ⟨rfl,finite.2⟩
    · exact ((by decide : (120 : Nat) ≠ 223) impossible.1).elim
  obtain ⟨c,needed,missing⟩ :=
    (compositeC.II25ForAnyPercept compositeAffectionLayer compositeHistory compositeExternalHistory
      (4 : Nat) (108 : Nat) false (Sum.inl 8) ⟨rfl,.inl ⟨rfl,rfl⟩⟩ ⟨rfl,rfl⟩).2.1
  have hc : c = (109 : Nat) := needed.elim And.right
    (fun impossible => ((by decide : (108 : Nat) ≠ 223) impossible.1).elim)
  have missingStill : ¬ historyWithOwnAndOneExternalRecovered.availableInIdea (Sum.inl 8) c := by
    rintro ((old | ownGiven) | extGiven)
    · exact missing old
    · exact (by decide : (109 : Nat) ≠ 6) (hc.symm.trans ownGiven.2)
    · exact (by decide : (109 : Nat) ≠ 121) (hc.symm.trans extGiven.2)
  have partConclusion :
      clarityWithOwnAndOneExternalRecovered.carriesConclusionAbout (Sum.inl 8) (108 : Nat) :=
    .inr ⟨rfl,rfl⟩
  exact ⟨rest,⟨rfl,.inl rfl⟩,own,ext,⟨partConclusion,c,needed,missingStill⟩,
    fun clear => missingStill (clear.2 (108 : Nat) partConclusion c needed)⟩

def historyWithReflectionOnlyRecovered : ExplanationScope featureConceptualEdgeEpisode :=
  addOneExplanatoryCoordinate compositeHistory (Sum.inl 219) (6 : Nat)

theorem compositeII29FixedPerceptAndReflectionSelectiveAccess :
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 219) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 219) =
      .existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 8)) ∧
    historyWithOwnBodyRecovered.availableInIdea (Sum.inl 8) (6 : Nat) ∧
    ¬ historyWithOwnBodyRecovered.availableInIdea (Sum.inl 219) (6 : Nat) ∧
    ¬ historyWithReflectionOnlyRecovered.availableInIdea (Sum.inl 8) (6 : Nat) ∧
    historyWithReflectionOnlyRecovered.availableInIdea (Sum.inl 219) (6 : Nat) := by
  obtain ⟨c,needed,baseMissing,_,reflectionMissing⟩ :=
    compositeActualII29ReflectionDoesNotSupplyMissingBasis
  have eq : c = (6 : Nat) := needed.elim And.right
    (fun impossible => ((by decide : (4 : Nat) ≠ 223) impossible.1).elim)
  subst c
  refine ⟨compositeActualII22ProperReflection.1,compositeActualII22ProperReflection.2.1,
    rfl,.inr ⟨rfl,rfl⟩,?_,?_,.inr ⟨rfl,rfl⟩⟩
  · rintro (old | add)
    · exact reflectionMissing old
    · have neq : (Sum.inl 219 : IdeaCoordinate) ≠ Sum.inl 8 := by intro z; cases z
      exact neq add.1
  · rintro (old | add)
    · exact baseMissing old
    · exact compositeActualII22ProperReflection.2.2.2 add.1

theorem compositeII29SameTrueReflectionNeedsAccessTransfer :
    ¬ ReflectiveAdequacyBridges historyWithReflectionOnlyRecovered := by
  intro bridge
  have needed : historyWithReflectionOnlyRecovered.requiredToExplain (4 : Nat) (6 : Nat) :=
    .inl ⟨.inr (.inl rfl),rfl⟩
  have comparison := compositeII29FixedPerceptAndReflectionSelectiveAccess.2.2.2.2.2
  exact comparison.1 (bridge.b29ReflectingPreservesBodyBasisAccess
    (3 : Nat) (4 : Nat) (Sum.inl 4) (Sum.inl 8) (Sum.inl 219) (6 : Nat) false
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl ⟨rfl,rfl⟩ needed comparison.2)

def oneReceivedEncounter (isolated : Bool) :
    EthicaClosed.ThroughIIConstitution.OrdinaryOrderScope compositeC compositeAffectionLayer where
  receivedEncounter b e o := b = (4 : Nat) ∧ e = (120 : Nat) ∧ o = true
  consideredAlone h o := isolated = true ∧ h = (3 : Nat) ∧ o = true
  encounterOccurs := by
    rintro b e o ⟨rfl,rfl,rfl⟩
    exact ⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,rfl⟩

theorem compositeII29cIsolationFlagNotNeededForFixedEncounter :
    ¬ (oneReceivedEncounter false).consideredAlone (3 : Nat) true ∧
    ∃ i k : IdeaCoordinate, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) true ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧
      featureConceptualEdgeBase.ideatum k = .existence (featureConceptualEdgeEpisode.ideaMode i) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧
      ¬ AdequatelyExplains compositeHistory i (120 : Nat) ∧
      ¬ AdequatelyExplains compositeHistory i (4 : Nat) ∧
      ¬ AdequatelyExplains compositeHistory k (223 : Nat) ∧
      ¬ compositeClarity.clearAndDistinctQuaMind (3 : Nat) i := by
  obtain ⟨b,j,own,primary,each⟩ := compositeC.II29cWithoutIsolationFlag compositeAffectionLayer
    (oneReceivedEncounter false) compositeHistory compositePartHistory compositeExternalHistory
    compositeOwnHistory compositeClarity compositeConfusion compositeReflectiveHistory
    compositeReflection compositeMeta (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have b4 : b = (4 : Nat) := own.2
  subst b
  have j4 : j = (Sum.inl 4 : IdeaCoordinate) := primary.1
  subst j
  exact ⟨fun iso => Bool.noConfusion iso.1,each (120 : Nat) true ⟨rfl,rfl,rfl⟩⟩

def durationWithOrdinaryBodyAccessRepaired : ExplanationScope featureConceptualEdgeEpisode :=
  addOneExplanatoryCoordinate compositeDurationHistory (Sum.inl 8) (6 : Nat)

def durationWith112AlsoRepaired : ExplanationScope featureConceptualEdgeEpisode :=
  addOneExplanatoryCoordinate durationWithOrdinaryBodyAccessRepaired (Sum.inl 8) (112 : Nat)

theorem compositeII30OrdinaryBodyExplanationDoesNotDecideDuration :
    AdequatelyExplains historyWithOwnBodyRecovered (Sum.inl 8) (4 : Nat) ∧
    compositeDurationNeeds (112 : Nat) (4 : Nat) ∧
    ¬ AdequatelyExplains durationWithOrdinaryBodyAccessRepaired (Sum.inl 8) (4 : Nat) ∧
    AdequatelyExplains durationWith112AlsoRepaired (Sum.inl 8) (4 : Nat) := by
  refine ⟨compositeII27SamePerceptOwnExplanationRepairedNotDirect.2.2.2.2,
    .inl ⟨rfl,.inl rfl⟩,?_,?_⟩
  · exact missingOtherCoordinateSurvives compositeDurationHistory (Sum.inl 8) (4 : Nat) (6 : Nat)
      (112 : Nat) (.inr (.inl ⟨rfl,.inl rfl⟩)) (compositeDurationMissing 112 (.inl rfl)) (by change (112 : Nat) ≠ 6; decide)
  · intro c need
    rcases need with (finite | unrelated) | ((⟨eq,_⟩) | ⟨_,bad⟩)
    · exact .inl (.inr ⟨rfl,finite.2⟩)
    · exact ((by decide : (4 : Nat) ≠ 223) unrelated.1).elim
    · exact .inr ⟨rfl,eq⟩
    · exact ((by decide : (4 : Nat) ≠ 120) bad).elim

theorem compositeII30ActualChainReaches112WithoutFixingEndpoint :
    (∃ c : Nat, featureConceptualEdgeBase.causes c (.existence (4 : Nat))) ∧
    (∀ c : Nat, featureConceptualEdgeBase.causes c (.existence (4 : Nat)) →
      ¬ featureConceptualEdgeEpisode.causesExistenceAlsoFixesDurationEnd c (4 : Nat)) ∧
    ∃ chain : Nat → featureConceptualEdgeBase.FiniteOperativeState (false : Bool),
      (chain 0).val.1 = (4 : Nat) ∧ (chain 1).val.1 = (108 : Nat) ∧
      (chain 2).val.1 = (112 : Nat) ∧
      (∀ n, featureConceptualEdgeBase.FiniteOperativePredecessor (false : Bool) (chain (n+1)) (chain n)) := by
  have durable : featureConceptualEdgeEpisode.Duration (4 : Nat) (false : Bool) false :=
    ⟨⟨.inl rfl,fun _ _ ht => .inl (.inr (ht.elim id (fun impossible => Bool.noConfusion impossible)))⟩,id⟩
  let root : featureConceptualEdgeBase.FiniteOperativeState (false : Bool) :=
    ⟨((4 : Nat),(false : Bool)),taggedFinite 4 (by decide),trivial⟩
  obtain ⟨chain,h0,steps⟩ := EthicaPartI.Extended.I28 compositeC.toThroughII.I (false : Bool) trivial root
  have c0 : (chain 0).val.1 = (4 : Nat) :=
    congrArg (fun r : featureConceptualEdgeBase.FiniteOperativeState (false : Bool) => r.val.1) h0
  have c1 : (chain 1).val.1 = (108 : Nat) :=
    (compositeDesignatedOperativePredecessor false (chain 1) (chain 0) (steps 0)).trans
      (congrArg occurrenceNext c0)
  have c2 : (chain 2).val.1 = (112 : Nat) :=
    (compositeDesignatedOperativePredecessor false (chain 2) (chain 1) (steps 1)).trans
      (congrArg occurrenceNext c1)
  exact ⟨⟨(108 : Nat),.inl (.inl (.inr ⟨by decide,rfl⟩))⟩,
    compositeC.toThroughII.II.val.property.d5 (4 : Nat) (false : Bool) (false : Bool) durable,
    chain,c0,c1,c2,steps⟩

def durationWithOrdinaryExternalAccessRepaired : ExplanationScope featureConceptualEdgeEpisode :=
  addOneExplanatoryCoordinate compositeDurationHistory (Sum.inl 8) (121 : Nat)

def durationWith124AlsoRepaired : ExplanationScope featureConceptualEdgeEpisode :=
  addOneExplanatoryCoordinate durationWithOrdinaryExternalAccessRepaired (Sum.inl 8) (124 : Nat)

theorem compositeII31OrdinaryExternalExplanationLeaves124Missing :
    AdequatelyExplains historyWithOneExternalRecovered (Sum.inl 8) (120 : Nat) ∧
    ¬ AdequatelyExplains durationWithOrdinaryExternalAccessRepaired (Sum.inl 8) (120 : Nat) ∧
    AdequatelyExplains durationWith124AlsoRepaired (Sum.inl 8) (120 : Nat) := by
  refine ⟨compositeII25SamePerceptOneExternalExplanationRepaired.2.2.1,?_,?_⟩
  · exact missingOtherCoordinateSurvives compositeDurationHistory (Sum.inl 8) (120 : Nat) (121 : Nat)
      (124 : Nat) (.inr (.inr ⟨rfl,rfl⟩)) (compositeDurationMissing 124 (.inr rfl)) (by change (124 : Nat) ≠ 121; decide)
  · intro c need
    rcases need with (finite | unrelated) | (⟨_,four | earlier⟩ | ⟨eq,_⟩)
    · exact .inl (.inr ⟨rfl,finite.2⟩)
    · exact ((by decide : (120 : Nat) ≠ 223) unrelated.1).elim
    · exact ((by decide : (120 : Nat) ≠ 4) four).elim
    · exact ((by decide : (120 : Nat) ≠ 108) earlier).elim
    · exact .inr ⟨rfl,eq⟩

theorem compositeII31cMissingDurationAndSameOrderInvarianceCoexist :
    ¬ AdequatelyExplains durationWithOrdinaryExternalAccessRepaired (Sum.inl 8) (120 : Nat) ∧
    ∀ v : Bool, featureConceptualEdgeBase.isCase v →
      featureConceptualEdgeBase.sameDivineOrder (false : Bool) v →
      (featureConceptualEdgeBase.existsIn (false : Bool) (120 : Nat) ↔
        featureConceptualEdgeBase.existsIn v (120 : Nat)) ∧
      ∀ u : Bool, featureConceptualEdgeBase.DeterminateIn (false : Bool) (120 : Nat) u ↔
        featureConceptualEdgeBase.DeterminateIn v (120 : Nat) u := by
  have duration : featureConceptualEdgeEpisode.Duration (120 : Nat) (false : Bool) false :=
    ⟨⟨.inl rfl,fun _ _ ht => .inl (.inr (ht.elim id (fun impossible => Bool.noConfusion impossible)))⟩,id⟩
  exact ⟨compositeII31OrdinaryExternalExplanationLeaves124Missing.2.1,
    (compositeC.II31c compositeDurationHistory compositeDurationScope (3 : Nat) (120 : Nat)
      (false : Bool) (true : Bool) (Sum.inl 8) (false : Bool) (false : Bool)
      rfl trivial (taggedFinite 120 (by decide)) trivial trivial duration
      ⟨rfl,.inr (.inr rfl)⟩ compositeActualAffectionBothBodies.2.2).2⟩



theorem compositeII31cTemporalAbsenceDoesNotRequireDifferentOrder :
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (false : Bool) (120 : Nat) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (120 : Nat) ∧
    compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) (true : Bool) ∧
    (∀ v : Bool, featureConceptualEdgeBase.isCase v →
      featureConceptualEdgeBase.sameDivineOrder (false : Bool) v →
      (featureConceptualEdgeBase.existsIn (false : Bool) (120 : Nat) ↔
        featureConceptualEdgeBase.existsIn v (120 : Nat))) := by
  have early := ((compositeII26ExactSourceForAbsent120 false true).mpr ⟨rfl,rfl⟩).1
  exact ⟨early,compositeActualDelayedTraceAndAssociation.2.1,compositeActualFalsePresence.1,
    fun v h same => (compositeII31cMissingDurationAndSameOrderInvarianceCoexist.2 v h same).1⟩

def featureSameAgreementWithoutTruth8 : EthicaPartI :=
  { featureConceptualEdgeBase with
    isTrueIdea := fun i => featureConceptualEdgeBase.isTrueIdea i ∧ i ≠ (Sum.inl 8 : IdeaCoordinate) }

def featureSameAgreementWithoutTruth8Core : EthicaPartI.CoreModel := by
  let old := featureConceptualEdgeCore.property
  exact ⟨featureSameAgreementWithoutTruth8,
    ⟨old.d1,old.d2Cross,old.d3,old.d5,old.a1,old.a2,old.a3,old.a4,old.a5,
      fun i trueHere => old.a6 i trueHere.1,old.a7⟩⟩

theorem compositeII32SameAgreementAndCauseDifferentTruth :
    let K := featureSameAgreementWithoutTruth8Core.val
    (∀ (i : IdeaCoordinate) t, K.agreesWith i t ↔ featureConceptualEdgeBase.agreesWith i t) ∧
    (∀ (c : Nat) t, K.causes c t ↔ featureConceptualEdgeBase.causes c t) ∧
    compositeTruth.referredToGodAsComplete (Sum.inl 8) ∧
    K.agreesWith (Sum.inl 8) (K.ideatum (Sum.inl 8)) ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inl 8) ∧ ¬ K.isTrueIdea (Sum.inl 8) := by
  have scope : compositeTruth.referredToGodAsComplete (Sum.inl 8) := .inl rfl
  have actual := compositeC.II32 compositeTruth (Sum.inl 8) scope
  exact ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,scope,actual.1,actual.2,fun bad => bad.2 rfl⟩

theorem compositeII32ComparatorRetainsExactCausalMatch :
    let K := featureSameAgreementWithoutTruth8Core.val
    ∃ c : Nat, ∃ j : IdeaCoordinate,
      K.ideatum j = .existence c ∧ K.causes c (K.ideatum (Sum.inl 8)) ∧
      featureConceptualEdgeEpisode.ideaConnection j (Sum.inl 8) ∧
      K.agreesWith (Sum.inl 8) (K.ideatum (Sum.inl 8)) ∧ ¬ K.isTrueIdea (Sum.inl 8) := by
  let K := featureSameAgreementWithoutTruth8Core.val
  obtain ⟨c,j,tag,edge⟩ := compositeTruth.b32DivineIdeaHasScopedCausalMatch (Sum.inl 8) (.inl rfl)
  have link : featureConceptualEdgeEpisode.ideaConnection j (Sum.inl 8) :=
    (EthicaPartII.Extended.II07 featureExtendedI featureJointThroughII.II
      c (8 : Nat) j (Sum.inl 8) tag rfl).mp edge
  have compared := compositeII32SameAgreementAndCauseDifferentTruth
  exact ⟨c,j,tag,edge,link,compared.2.2.2.1,compared.2.2.2.2.2⟩

/-- The occurring idea-mode under a false judgment is a live candidate
for comparison, not already the definition of a positive form of error. -/
def liveFormCandidateAtFalsePresentation (x : Nat) (i : IdeaCoordinate) : Prop :=
  x = featureConceptualEdgeEpisode.ideaMode (Sum.inl 8) ∧
    i = Sum.inl 8 ∧ compositeJudgment.judgmentFalseIn i (3 : Nat)

theorem compositeII33FalsePresentationCandidateFailsOnlyDisagreement :
    (∃ x i, liveFormCandidateAtFalsePresentation x i) ∧
    (∀ x i, liveFormCandidateAtFalsePresentation x i → featureConceptualEdgeBase.Exists x) ∧
    (∀ g x i, featureConceptualEdgeBase.God g → featureConceptualEdgeBase.InGod g x →
      featureConceptualEdgeBase.ConceivedThroughGod g x → liveFormCandidateAtFalsePresentation x i →
      compositeTruth.referredToGodAsComplete i) ∧
    ¬ (∀ x i, liveFormCandidateAtFalsePresentation x i →
      ¬ featureConceptualEdgeBase.agreesWith i (featureConceptualEdgeBase.ideatum i)) := by
  let mode := featureConceptualEdgeEpisode.ideaMode (Sum.inl 8)
  have live : liveFormCandidateAtFalsePresentation mode (Sum.inl 8) :=
    ⟨rfl,rfl,compositeActualFalsePresence⟩
  refine ⟨⟨mode,Sum.inl 8,live⟩,?_,?_,?_⟩
  · rintro x i ⟨rfl,_,_⟩
    trivial
  · intro g x i hg inGod depends claim
    exact .inl claim.2.1
  · intro disagree
    have comparison := compositeII32SameAgreementAndCauseDifferentTruth
    exact disagree mode (Sum.inl 8) live comparison.2.2.2.1

theorem compositeII33RemovingTruthLabelDoesNotMakePositiveMismatch :
    let K := featureSameAgreementWithoutTruth8Core.val
    compositeJudgment.judgmentFalseIn (Sum.inl 8) (3 : Nat) ∧
    ¬ K.isTrueIdea (Sum.inl 8) ∧
    K.agreesWith (Sum.inl 8) (K.ideatum (Sum.inl 8)) ∧
    ¬ ∃ x, liveFormCandidateAtFalsePresentation x (Sum.inl 8) ∧
      ¬ K.agreesWith (Sum.inl 8) (K.ideatum (Sum.inl 8)) := by
  have only := compositeII32SameAgreementAndCauseDifferentTruth
  exact ⟨compositeActualFalsePresence,only.2.2.2.2.2,only.2.2.2.1,
    fun ⟨_,_,mismatch⟩ => mismatch only.2.2.2.1⟩

def completeScopeWithoutCommonSeed (i : IdeaCoordinate) : Prop :=
  compositeTruth.referredToGodAsComplete i ∧ i ≠ Sum.inr 4

theorem completeScopeWithoutCommonSeedAgreement :
    DivineAgreementScopeLaws featureConceptualEdgeEpisode completeScopeWithoutCommonSeed :=
  ⟨fun i full => compositeTruth.b32DivineIdeaHasScopedCausalMatch i full.1,
    fun i c j full tag link => compositeTruth.b32DivineMatchedOrderYieldsAgreement i c j full.1 tag link⟩

theorem compositeII34ActualAdequateSeedNeedsAdmissionToRestrictedScope :
    let i : IdeaCoordinate := Sum.inr 4
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧
    featureConceptualEdgeEpisode.divineIdeaQuaMind i (3 : Nat) ∧
    featureConceptualEdgeEpisode.AdequateIdea i ∧
    compositeTruth.adequacyInMind i (3 : Nat) ∧
    featureConceptualEdgeBase.isTrueIdea i ∧
    ¬ (∀ h : Nat, ∀ k : IdeaCoordinate, featureConceptualEdgeEpisode.divineIdeaQuaMind k h →
      featureConceptualEdgeEpisode.AdequateIdea k →
      compositeTruth.adequacyInMind k h → completeScopeWithoutCommonSeed k) := by
  let i : IdeaCoordinate := Sum.inr 4
  have seen : featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i :=
    .inl ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩
  have qua := ((EthicaPartII.Extended.II11c compositeC.toThroughII.I compositeC.toThroughII.II
    compositeC.humanOrigin compositeC.constitution compositeC.partInIntellect
    (3 : Nat) rfl trivial).2 i).mpr seen
  have adequate := compositeCommonSeedAdequate
  have own : compositeTruth.adequacyInMind i (3 : Nat) := ⟨seen,adequate⟩
  have isTrue := compositeC.II34 compositeTruth (3 : Nat) i rfl trivial seen adequate own
  exact ⟨seen,qua,adequate,own,isTrue,fun admitted => (admitted (3 : Nat) i qua adequate own).2 rfl⟩

theorem completeScopeWithoutCommonSeedStillConvertsAgreement :
    ∀ i : IdeaCoordinate, completeScopeWithoutCommonSeed i →
      featureConceptualEdgeBase.agreesWith i (featureConceptualEdgeBase.ideatum i) →
      featureConceptualEdgeBase.isTrueIdea i :=
  fun i full agree => compositeTruth.b32AgreementIsSufficientForTruthOnDivineScope i full.1 agree

def correctionPerceivedButJudgmentUnchanged : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { featureConceptualEdgeEpisode with
    perceivesOccurrenceIdea := fun h i => featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∨
      (h = (3 : Nat) ∧ i = (Sum.inl 120 : IdeaCoordinate)) }

def truthWithCorrectionPerceived : TruthBridges correctionPerceivedButJudgmentUnchanged where
  referredToGodAsComplete := compositeTruth.referredToGodAsComplete
  adequacyInMind i h := correctionPerceivedButJudgmentUnchanged.perceivesOccurrenceIdea h i ∧
    correctionPerceivedButJudgmentUnchanged.AdequateIdea i
  positiveFormOfError := compositeTruth.positiveFormOfError
  b32DivineIdeaHasScopedCausalMatch := compositeTruth.b32DivineIdeaHasScopedCausalMatch
  b32DivineMatchedOrderYieldsAgreement := compositeTruth.b32DivineMatchedOrderYieldsAgreement
  b32AgreementIsSufficientForTruthOnDivineScope := compositeTruth.b32AgreementIsSufficientForTruthOnDivineScope
  b33PositiveErrorWouldHaveActualMode := compositeTruth.b33PositiveErrorWouldHaveActualMode
  b33AdmitPositiveCandidateToCompleteGodScope := compositeTruth.b33AdmitPositiveCandidateToCompleteGodScope
  b33ErrorFormDisagreesWithItsObject := compositeTruth.b33ErrorFormDisagreesWithItsObject
  b34AdequateQuaMindBelongsToCompleteScope := fun _ _ _ adequate _ => .inr adequate

def judgmentWithUnappliedCorrection :
    ErrorVocabulary correctionPerceivedButJudgmentUnchanged truthWithCorrectionPerceived where
  judgmentFalseIn := compositeJudgment.judgmentFalseIn
  totalIgnoranceIn i h := ¬ correctionPerceivedButJudgmentUnchanged.perceivesOccurrenceIdea h i
  requiredCorrectiveIdea := compositeJudgment.requiredCorrectiveIdea
  particularMindView := compositeJudgment.particularMindView
  judgmentUsesCompleteScope := compositeJudgment.judgmentUsesCompleteScope

theorem compositeII35SameFalsePresentationWithPerceivedCorrection :
    judgmentWithUnappliedCorrection.judgmentFalseIn (Sum.inl 8) (3 : Nat) ∧
    correctionPerceivedButJudgmentUnchanged.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 120) ∧
    ¬ judgmentWithUnappliedCorrection.totalIgnoranceIn (Sum.inl 8) (3 : Nat) ∧
    ¬ IncompleteJudgment correctionPerceivedButJudgmentUnchanged judgmentWithUnappliedCorrection
      (Sum.inl 8) (3 : Nat) := by
  have correction := Or.inr (a := featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 120))
    (show (3 : Nat) = 3 ∧ (Sum.inl 120 : IdeaCoordinate) = Sum.inl 120 from ⟨rfl,rfl⟩)
  refine ⟨compositeActualFalsePresence,correction,fun ignorance =>
    ignorance (.inl compositeActualAffectionBothBodies.2.2),?_⟩
  rintro ⟨_,k,known,missing⟩
  have hk : k = (Sum.inl 120 : IdeaCoordinate) := known.2
  subst k
  exact missing correction

theorem compositeII35FalsityPartitionNeedsPerceivedCorrectionExclusion :
    ¬ ErrorBridges correctionPerceivedButJudgmentUnchanged judgmentWithUnappliedCorrection := by
  intro bridge
  have same := compositeII35SameFalsePresentationWithPerceivedCorrection
  rcases bridge.b35FalsityPartition (Sum.inl 8) (3 : Nat) same.1 with positive | zero | lacks
  · obtain ⟨x,bad⟩ := positive
    exact compositeC.II33 compositeTruth ⟨x,Sum.inl 8,bad⟩
  · exact same.2.2.1 zero
  · exact same.2.2.2 lacks

def judgmentMarkingFalsePresentationComplete :
    ErrorVocabulary featureConceptualEdgeEpisode compositeTruth :=
  { compositeJudgment with judgmentUsesCompleteScope := fun i h =>
      compositeJudgment.judgmentUsesCompleteScope i h ∨
        (i = (Sum.inl 8 : IdeaCoordinate) ∧ h = (3 : Nat)) }

theorem markedFalsePresentationStillUsesGodScope :
    ∀ i h, judgmentMarkingFalsePresentationComplete.judgmentUsesCompleteScope i h →
      compositeTruth.referredToGodAsComplete i := by
  intro i h full
  rcases full with old | new
  · exact compositeJudgmentBridges.b36CompleteJudgmentUsesDivineIdea i h old
  · exact .inl new.1

theorem compositeII36SameCausalModesWithConflictingCompleteJudgmentMark :
    let i : IdeaCoordinate := Sum.inl 8
    let j : IdeaCoordinate := Sum.inr 4
    (∀ k : IdeaCoordinate, k = i ∨ k = j →
      (featureConceptualEdgeBase.existsIn (false : Bool) (featureConceptualEdgeEpisode.ideaMode k) ↔
       featureConceptualEdgeBase.existsIn (true : Bool) (featureConceptualEdgeEpisode.ideaMode k)) ∧
      ∀ o : Bool, featureConceptualEdgeBase.DeterminateIn false (featureConceptualEdgeEpisode.ideaMode k) o ↔
        featureConceptualEdgeBase.DeterminateIn true (featureConceptualEdgeEpisode.ideaMode k) o) ∧
    judgmentMarkingFalsePresentationComplete.judgmentUsesCompleteScope i (3 : Nat) ∧
    featureConceptualEdgeBase.isTrueIdea i ∧
    judgmentMarkingFalsePresentationComplete.judgmentFalseIn i (3 : Nat) := by
  have fixed := compositeC.II36 compositeTruth compositeJudgment compositeJudgmentBridges
    (Sum.inl 8) (Sum.inr 4) (3 : Nat) (0 : Nat) (mixedGodAt (O := Bool)) trivial trivial
    compositeActualFalsePresence ⟨rfl,rfl⟩ (false : Bool) (true : Bool) trivial trivial trivial
  exact ⟨fixed.2.1,.inr ⟨rfl,rfl⟩,compositeActualII32ToII36TruthAndError.1,
    compositeActualFalsePresence⟩

theorem compositeII36CausalInvarianceDoesNotExcludeMarkedFalsity :
    ¬ ErrorBridges featureConceptualEdgeEpisode judgmentMarkingFalsePresentationComplete := by
  intro X
  have fact := compositeII36SameCausalModesWithConflictingCompleteJudgmentMark.2
  exact X.b36TrueIdeaInCompleteJudgmentExcludesFalsity (Sum.inl 8) (3 : Nat)
    fact.1 fact.2.1 fact.2.2

/-- Same extensional family as the shared extension feature, with a
coordinate distinct from body 4. No intrinsic case is changed. -/
def compositeCommonAtSeparateCoordinate : CommonalityVocabulary featureConceptualEdgeEpisode where
  hasFeature (a x : Nat) := a = 8 ∧ occurrenceAssigned x 1
  partOf := compositeCommon.partOf
  featureConceivedWhenBearerIs _ _ _ has _ _ :=
    .inr (fun eq => (by decide : (3 : Nat) ≠ 8) (eq.symm.trans has.1))

theorem compositeII37EvenDistinctSharedCoordinateCanBeIntrinsicallyInseparable :
    (8 : Nat) ≠ 4 ∧
    CommonInFamily featureConceptualEdgeEpisode compositeCommonAtSeparateCoordinate
      featureConceptualEdgeEpisode.Body (8 : Nat) ∧
    featureConceptualEdgeEpisode.EssentialByDoubleDependence (8 : Nat) (4 : Nat) ∧
    ¬ ConceptCanBeSeparatedInsideFamily featureConceptualEdgeEpisode featureConceptualEdgeEpisode.Body (4 : Nat) := by
  refine ⟨by decide,?_,?_,compositeII37BodySeparabilityIsAbsent⟩
  · refine ⟨fun x bx => ⟨rfl,(compositeSharedBodyFeature.1 x bx).2⟩,?_⟩
    intro x p bx px
    have prev := compositeSharedBodyFeature.2 x p bx px
    exact ⟨fun h => ⟨rfl,(prev.mp ⟨rfl,h.2⟩).2⟩,
      fun h => ⟨rfl,(prev.mpr ⟨rfl,h.2⟩).2⟩⟩
  · intro w allowed
    have body : w = false ∨ (4 : Nat) ≠ 3 := .inr (by decide)
    have feature : w = false ∨ (8 : Nat) ≠ 3 := .inr (by decide)
    exact ⟨⟨fun _ => feature,fun _ => body⟩,⟨fun _ => feature,fun _ => body⟩⟩

def commonReadoutAlsoAllowsAffection (h a : Nat) (q : IdeaCoordinate) : Prop :=
  compositeCommonLayer.asCommon h a q ∨
    (h = (3 : Nat) ∧ a = (4 : Nat) ∧ q = Sum.inl 8)

theorem compositeII38SameSharedFeatureDoesNotGiveEveryReadoutItsMarks :
    CommonInFamily featureConceptualEdgeEpisode compositeCommon featureConceptualEdgeEpisode.Body (4 : Nat) ∧
    commonReadoutAlsoAllowsAffection (3 : Nat) (4 : Nat) (Sum.inl 8) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    compositeNotion.isIdeaOfFeature (Sum.inr 4) (4 : Nat) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4) ∧
    ¬ featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 8) := by
  have common := compositeActualII38IndependentCommonFeatureAccess
  exact ⟨common.1,.inr ⟨rfl,rfl,rfl⟩,compositeActualAffectionBothBodies.2.2,⟨rfl,rfl⟩,
    common.2.1,common.2.2,compositeII25ExternalCauseUnchangedInSelectiveRepair.2.2.2.2.1⟩

theorem compositeII38ExactMarkTransferFailsIfAffectionIsNewReadout :
    ¬ (∀ (h a : Nat) (k q mark : IdeaCoordinate), commonReadoutAlsoAllowsAffection h a q →
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea h q →
      compositeNotion.isIdeaOfFeature k a →
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea h k →
      featureConceptualEdgeEpisode.genuineIntrinsicIdeaMark mark →
      featureConceptualEdgeEpisode.hasIntrinsicIdeaMark k mark →
      featureConceptualEdgeEpisode.hasIntrinsicIdeaMark q mark) := by
  intro transfer
  have gap := compositeII38SameSharedFeatureDoesNotGiveEveryReadoutItsMarks.2
  exact gap.2.2.2.2.2 (fun mark real => transfer 3 4 (Sum.inr 4) (Sum.inl 8) mark
    gap.1 gap.2.1 gap.2.2.1 gap.2.2.2.1 real (gap.2.2.2.2.1 mark real))

def localBodies4And120 (x : Nat) : Prop :=
  featureConceptualEdgeEpisode.Body x ∧ (x = 4 ∨ x = 120)

theorem compositeII39LocalFamilyRetainsTheSharedPartWholeFeature :
    CommonInFamily featureConceptualEdgeEpisode compositeCommon localBodies4And120 (4 : Nat) :=
  ⟨fun x hx => compositeSharedBodyFeature.1 x hx.1,
    fun x p hx hp => compositeSharedBodyFeature.2 x p hx.1 hp⟩

theorem compositeII39LocalProjectionSurvivesSelectiveExternalExplanationRepair :
    compositeMotion.jointlyDeterminesEffect (4 : Nat) (120 : Nat) (true : Bool) ∧
    featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) true ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    compositeNotion.isIdeaOfFeature (Sum.inr 4) (4 : Nat) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4) ∧
    ¬ AdequatelyExplains compositeHistory (Sum.inl 8) (120 : Nat) ∧
    AdequatelyExplains historyWithOneExternalRecovered (Sum.inl 8) (120 : Nat) := by
  have ext := compositeBodyAt 120 (by decide) rfl
  have joint : compositeMotion.jointlyDeterminesEffect (4 : Nat) (120 : Nat) true :=
    ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨i,k,rep,seen,feature,known,adequate⟩ :=
    compositeC.II39 compositeAffectionLayer compositeCommonLayer localBodies4And120
      (4 : Nat) (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) true rfl trivial
      (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩ ext compositeII39LocalFamilyRetainsTheSharedPartWholeFeature
      ⟨featureOwnBody,.inl rfl⟩ ⟨ext,.inr rfl⟩ joint ⟨joint,rfl⟩
  have si : i = (Sum.inl 8 : IdeaCoordinate) := rep.1
  have sk : k = (Sum.inr 4 : IdeaCoordinate) := feature.1
  subst i
  subst k
  exact ⟨joint,rep,seen,feature,known,adequate,compositeActualII39II40CommonNotion.1,
    compositeII25SamePerceptOneExternalExplanationRepaired.2.2.1⟩

/-- A distinct adequate conclusion of II.40 is not a second
operative common feature for the lower bound in II.39c. -/
theorem compositeII39cTwoAdequateIdeasButNoSecondOperativeFeature :
    AtLeast IdeaCoordinate 2 (fun i =>
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧
        featureConceptualEdgeEpisode.AdequateIdea i) ∧
    ¬ AtLeast Nat 2 (fun a =>
      CommonInFamily featureConceptualEdgeEpisode compositeCommon localBodies4And120 a ∧
        ∃ e o, featureConceptualEdgeEpisode.Body e ∧ localBodies4And120 e ∧
          compositeMotion.jointlyDeterminesEffect (4 : Nat) e o ∧
          compositeNotion.actsThroughFeature (4 : Nat) e o a) := by
  let f : Fin 2 → IdeaCoordinate := fun j => if j.val = 0 then Sum.inr 4 else Sum.inr 6
  refine ⟨⟨f,?_,?_⟩,?_⟩
  · intro j
    change (featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat)
      (if j.val = 0 then Sum.inr 4 else Sum.inr 6) ∧
      featureConceptualEdgeEpisode.AdequateIdea
        (if j.val = 0 then Sum.inr 4 else Sum.inr 6))
    split
    · exact compositeII39LocalProjectionSurvivesSelectiveExternalExplanationRepair.2.2.2.2.1 |> fun seen =>
        ⟨seen,compositeII39LocalProjectionSurvivesSelectiveExternalExplanationRepair.2.2.2.2.2.1⟩
    · exact compositeActualII39II40CommonNotion.2.2
  · intro i j eq
    show i = j
    apply Fin.ext
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact hi.trans hj.symm
    · dsimp only [f] at eq
      rw [if_pos hi, if_neg hj] at eq
      cases eq
    · dsimp only [f] at eq
      rw [if_neg hi, if_pos hj] at eq
      cases eq
    · have il := i.isLt
      have jl := j.isLt
      omega
  · rintro ⟨g,qual,inj⟩
    have single (i : Fin 2) : g i = 4 := by
      obtain ⟨_,e,o,_,_,_,acts⟩ := qual i
      exact acts.2
    exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 ((single 0).trans (single 1).symm))

/-- Remove the intrinsic marks from only the actual conclusion of
the in-mind derivation; keep the same scope and its accessible input. -/
def ii40WithoutOutputMarks : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { featureConceptualEdgeEpisode with
    hasIntrinsicIdeaMark := fun i m =>
      featureConceptualEdgeEpisode.hasIntrinsicIdeaMark i m ∧ i ≠ (Sum.inr 6 : IdeaCoordinate) }

theorem ii40WithoutOutputMarksPreservesCore : ii40WithoutOutputMarks.CoreLaws := by
  let old := featureRepairedPartIICore
  exact ⟨old.d2,old.d3,old.d5,old.d6,old.a1,old.a2,old.a3,old.a4,old.a5⟩

theorem compositeII40ActualScopedDerivationDoesNotDetermineOutputMarks :
    compositeActualDerivation.followsQuaMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
    ii40WithoutOutputMarks.divineIdeaQuaMind (Sum.inr 6) (3 : Nat) ∧
    ii40WithoutOutputMarks.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) ∧
    ii40WithoutOutputMarks.AdequateIdea (Sum.inr 4) ∧
    ¬ ii40WithoutOutputMarks.AdequateIdea (Sum.inr 6) := by
  have path : compositeActualDerivation.followsQuaMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) :=
    ⟨rfl,rfl,rfl⟩
  refine ⟨path,compositeActualDerivation.b40ConclusionRemainsInMind _ _ _ path,
    compositeActualII39II40CommonNotion.2.2.1,?_,?_⟩
  · intro mark real
    exact ⟨compositeCommonSeedAdequate mark real,fun same => (by decide : (4 : Nat) ≠ 6) (Sum.inr.inj same)⟩
  · intro adequate
    exact (adequate (Sum.inl 0) trivial).2 rfl

theorem compositeII40ExactMarkPreservationFailsInComparingVocabulary :
    ¬ ∃ D : EthicaPartII.DerivationBridges ii40WithoutOutputMarks,
      D.followsQuaMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) := by
  rintro ⟨D,path⟩
  have available := compositeII40ActualScopedDerivationDoesNotDetermineOutputMarks.2.2.2.1
  exact compositeII40ActualScopedDerivationDoesNotDetermineOutputMarks.2.2.2.2
    (fun mark real => D.b40IntrinsicMarksPreserved _ _ _ path mark real
      (fun p mem => (List.mem_singleton.mp mem).symm ▸ available mark real))

/-- Classification by the same generating derivation, without
making the conclusion's adequacy a condition of that classification. -/
def ii41SameRoutesWithoutOutputMarks : KnowledgeRoutes ii40WithoutOutputMarks where
  learnedFromFragmentarySensation := compositeKnowledgeRoutes.learnedFromFragmentarySensation
  learnedFromSigns := compositeKnowledgeRoutes.learnedFromSigns
  learnedFromCommonNotions := compositeKnowledgeRoutes.learnedFromCommonNotions
  proceedsFromAdequateAttributeEssence := compositeKnowledgeRoutes.proceedsFromAdequateAttributeEssence
  distinguishesBy h i :=
    compositeKnowledgeRoutes.learnedFromCommonNotions h i ∧ ii40WithoutOutputMarks.AdequateIdea i

theorem compositeII41RationalRouteNeedsAdequacyAdmission :
    IsKind ii40WithoutOutputMarks ii41SameRoutesWithoutOutputMarks (3 : Nat) (Sum.inr 6) .second ∧
    ii40WithoutOutputMarks.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inr 6) ∧
    ¬ ii40WithoutOutputMarks.AdequateIdea (Sum.inr 6) := by
  exact ⟨compositeActualII41II42DistinctRoutes.2.2.1,
    compositeII40ActualScopedDerivationDoesNotDetermineOutputMarks.2.2.1,
    compositeActualII41II42DistinctRoutes.2.2.2.1,
    compositeII40ActualScopedDerivationDoesNotDetermineOutputMarks.2.2.2.2⟩

theorem compositeII41ExactAdequacyBridgeFailsDespiteTruthInComparingVocabulary
    (R : TruthBridges ii40WithoutOutputMarks) (E : ErrorVocabulary ii40WithoutOutputMarks R) :
    ¬ KnowledgeKindBridges ii40WithoutOutputMarks ii41SameRoutesWithoutOutputMarks R E := by
  intro K
  have seen := compositeII41RationalRouteNeedsAdequacyAdmission
  exact seen.2.2.2
    (K.b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea (3 : Nat) (Sum.inr 6) (.inl seen.1)).2.1

/-- Permit a sign-route label for the independently reasoned token.
The operation does not add adequacy or a ground of discrimination. -/
def ii42AlsoSignRoute : KnowledgeRoutes featureConceptualEdgeEpisode :=
  { compositeKnowledgeRoutes with
    learnedFromSigns := fun h i => h = (3 : Nat) ∧ i = (Sum.inr 6 : IdeaCoordinate) }

theorem ii42AlsoSignRouteAdmitsAllKnowledgeKindBridges :
    KnowledgeKindBridges featureConceptualEdgeEpisode ii42AlsoSignRoute
      compositeTruth compositeJudgment where
  b41IncompleteFalseJudgmentArisesFromFirstOrigin _ _ bad _ := .inl bad.1
  b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea :=
    compositeKnowledgeBridges.b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea
  b42DiscriminationRequiresAdequateAssessment :=
    compositeKnowledgeBridges.b42DiscriminationRequiresAdequateAssessment
  b42AdequateDiscriminationExhaustsRationalAndIntuitiveRoutes :=
    compositeKnowledgeBridges.b42AdequateDiscriminationExhaustsRationalAndIntuitiveRoutes
  b42NoFirstOriginAloneSuffices := by
    intro h i first none adequate
    rcases first with ordinary | sign
    · exact compositeKnowledgeBridges.b42NoFirstOriginAloneSuffices h i (.inl ordinary) none adequate
    · obtain ⟨hh,hi⟩ := sign
      subst h; subst i
      exact none (.inl compositeActualII41II42DistinctRoutes.2.2.1)

theorem compositeII42CoexistingSignRouteDoesNotCancelIndependentDiscrimination :
    IsKind featureConceptualEdgeEpisode ii42AlsoSignRoute (3 : Nat) (Sum.inr 6) .first ∧
    IsKind featureConceptualEdgeEpisode ii42AlsoSignRoute (3 : Nat) (Sum.inr 6) .second ∧
    ii42AlsoSignRoute.distinguishesBy (3 : Nat) (Sum.inr 6) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 6) ∧
    ¬ ii42AlsoSignRoute.distinguishesBy (3 : Nat) (Sum.inl 8) := by
  have second := compositeActualII41II42DistinctRoutes.2.2.1
  have distinct := compositeActualII41II42DistinctRoutes.2.2.2.2
  have law := compositeC.II42 compositeTruth compositeJudgment ii42AlsoSignRoute
    ii42AlsoSignRouteAdmitsAllKnowledgeKindBridges (3 : Nat) (Sum.inr 6)
  refine ⟨.inr ⟨rfl,rfl⟩,second,distinct,(law.1 distinct).1,?_⟩
  exact compositeActualII41II42DistinctRoutes.2.1

/-- The true rational idea is still perceived. Only access and
qualification of its reflexive token are removed for this subject. -/
def ii43RationalReflectionWithoutAccess : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { featureConceptualEdgeEpisode with
    divineIdeaQuaMind := fun i h => featureConceptualEdgeEpisode.divineIdeaQuaMind i h ∧
      ¬ (i = (Sum.inl 106 : IdeaCoordinate) ∧ h = (3 : Nat))
    perceivesOccurrenceIdea := fun h i => featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
      ¬ (i = (Sum.inl 106 : IdeaCoordinate) ∧ h = (3 : Nat)) }

theorem ii43RationalReflectionWithoutAccessCore : ii43RationalReflectionWithoutAccess.CoreLaws :=
  let old := featureRepairedPartIICore
  ⟨old.d2,old.d3,old.d5,old.d6,old.a1,old.a2,old.a3,old.a4,old.a5⟩

theorem compositeII43TrueAdequateReflectionNeedNotBeAccessibleToSameMind :
    let N := ii43RationalReflectionWithoutAccess
    let h := (3 : Nat)
    let i := (Sum.inr 6 : IdeaCoordinate)
    let k := (Sum.inl 106 : IdeaCoordinate)
    N.perceivesOccurrenceIdea h i ∧ N.divineIdeaQuaMind i h ∧ N.AdequateIdea i ∧
    featureConceptualEdgeBase.isTrueIdea i ∧
    featureConceptualEdgeBase.ideatum k = .existence (N.ideaMode i) ∧
    featureConceptualEdgeBase.FiniteDeterminate (N.ideaMode k) ∧
    featureConceptualEdgeBase.InGod (0 : Nat) (N.ideaMode k) ∧
    N.AdequateIdea k ∧ featureConceptualEdgeBase.isTrueIdea k ∧
    (∀ a j, N.divineIdeaQuaMind j a ↔ N.perceivesOccurrenceIdea a j) ∧
    ¬ ∃ q, featureConceptualEdgeBase.ideatum q = .existence (N.ideaMode i) ∧
      N.perceivesOccurrenceIdea h q := by
  dsimp only
  obtain ⟨q,tgt,fin,inside,_,ad,truth,_⟩ := compositeActualII43ScopedRationalReflection
  have eq : q = (Sum.inl 106 : IdeaCoordinate) := existenceTag q 106 tgt
  subst q
  have orig := compositeActualII39II40CommonNotion.2.2
  have seen : ii43RationalReflectionWithoutAccess.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) :=
    ⟨orig.1,fun nope => Sum.noConfusion nope.1⟩
  refine ⟨seen,seen,orig.2,compositeActualII41II42DistinctRoutes.2.2.2.1,tgt,fin,inside,ad,truth,
    fun _ _ => Iff.rfl,?_⟩
  rintro ⟨q,tt,ss⟩
  have qeq : q = (Sum.inl 106 : IdeaCoordinate) := existenceTag q 106 tt
  exact ss.2 ⟨qeq,rfl⟩

/-- Test the scope of the existing necessity bridge. Its law is
unchanged if recognition is filtered by the existence-target tag. -/
def ii44ExistenceOnlyView : NecessityViewBridges featureConceptualEdgeEpisode compositeKnowledgeRoutes where
  perceivesAsNecessary _ i := ∃ x, featureConceptualEdgeBase.ideatum i = .existence x
  b44AgreementWithInvariantOrderIsRecognizedAsNecessary _ _ x _ tag _ _ := ⟨x,tag⟩

def ii44ViewAlsoAdmittingTheActualEssence : NecessityViewBridges featureConceptualEdgeEpisode compositeKnowledgeRoutes where
  perceivesAsNecessary h i := ii44ExistenceOnlyView.perceivesAsNecessary h i ∨
    (h = (3 : Nat) ∧ featureConceptualEdgeBase.ideatum i = .essence (6 : Nat))
  b44AgreementWithInvariantOrderIsRecognizedAsNecessary _ _ x _ tag _ _ := .inl ⟨x,tag⟩

theorem compositeII44SameExistenceBridgeDoesNotFixTheEssenceCase :
    IsKind featureConceptualEdgeEpisode compositeKnowledgeRoutes (3 : Nat) (Sum.inr 6) .second ∧
    featureConceptualEdgeBase.isTrueIdea (Sum.inr 6) ∧
    featureConceptualEdgeBase.ideatum (Sum.inr 6) = .essence (6 : Nat) ∧
    (∀ h i x, featureConceptualEdgeBase.ideatum i = .existence x →
      (ii44ExistenceOnlyView.perceivesAsNecessary h i ↔
        ii44ViewAlsoAdmittingTheActualEssence.perceivesAsNecessary h i)) ∧
    ¬ ii44ExistenceOnlyView.perceivesAsNecessary (3 : Nat) (Sum.inr 6) ∧
    ii44ViewAlsoAdmittingTheActualEssence.perceivesAsNecessary (3 : Nat) (Sum.inr 6) := by
  have old := compositeII44ActualReasonedIdeaHasEssenceTarget
  refine ⟨old.1,compositeActualII41II42DistinctRoutes.2.2.2.1,old.2.1,?_,old.2.2,.inr ⟨rfl,old.2.1⟩⟩
  intro h i x tag
  exact ⟨Or.inl,fun _ => ⟨x,tag⟩⟩

/-- In the actual delayed case, a single perception presents more
than one outside body. Neither is its direct existence ideatum. -/
theorem compositeII44c1DelayedPresentationIsNotItsExistenceTarget :
    compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) true ∧
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) (Sum.inl 8) true ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (120 : Nat) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase (true : Bool) (108 : Nat) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 8) = .existence (8 : Nat) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 8) ≠ .existence (120 : Nat) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 8) ≠ .existence (108 : Nat) := by
  exact ⟨compositeOperation120.presented,compositeOperation108.presented,
    compositeActualDelayedTraceAndAssociation.2.1,
    compositeActualDelayedTraceAndAssociation.2.2.1,rfl,
    fun wrong => (by decide : (8 : Nat) ≠ 120) (EthicaTarget.existence.inj wrong),
    fun wrong => (by decide : (8 : Nat) ≠ 108) (EthicaTarget.existence.inj wrong)⟩

/-- Both outside objects are presented at the same recorded time,
and the same cue has distinct operation records. This does not
supply two distinct recorded recall dates for the fixed association. -/
theorem compositeII44c1ScholiumJointPresenceDoesNotSupplyTwoRecallDates :
    compositeImagination.returnedFromTrace (4 : Nat) (120 : Nat) true ∧
    compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) true ∧
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) (Sum.inl 8) true ∧
    compositeMotion.jointlyDeterminesEffect (4 : Nat) (120 : Nat) true ∧
    compositeMotion.jointlyDeterminesEffect (4 : Nat) (108 : Nat) false ∧
    compositeImagination.remembersAt (3 : Nat) (108 : Nat) true ∧
    ¬ ∃ t u : Bool, t ≠ u ∧
      compositeImagination.remembersAt (3 : Nat) (108 : Nat) t ∧
      compositeImagination.remembersAt (3 : Nat) (108 : Nat) u := by
  have both := compositeII44c1DelayedPresentationIsNotItsExistenceTarget
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,both.1,both.2.1,
    ⟨rfl,.inr ⟨rfl,rfl⟩⟩,⟨rfl,.inl ⟨rfl,rfl⟩⟩,
    compositeActualDelayedTraceAndAssociation.2.2.2.2,?_⟩
  rintro ⟨t,u,diff,first,second⟩
  exact diff (first.2.1.trans second.2.1.symm)

/-- The same actual shared, adequate witness later serves in the V.29
route. That does not discharge the non-essentiality premise of the
second printed II.44c2 route in the current common vocabulary. -/
theorem compositeII44c2SameSeedDoesNotDischargeCommonNonessentiality :
    CommonInFamily featureConceptualEdgeEpisode compositeCommon featureConceptualEdgeEpisode.Body (4 : Nat) ∧
    compositeCommonLayer.asCommon (3 : Nat) (4 : Nat) (Sum.inr 4) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4) ∧
    compositeUnderEternity (3 : Nat) (4 : Nat) (Sum.inr 4) ∧
    ¬ (∀ x, featureConceptualEdgeEpisode.Body x →
      ¬ featureConceptualEdgeEpisode.EssentialByDoubleDependence (4 : Nat) x) ∧
    ¬ (∀ x, featureConceptualEdgeEpisode.Body x →
      ConceptCanBeSeparatedInsideFamily featureConceptualEdgeEpisode featureConceptualEdgeEpisode.Body x) := by
  refine ⟨compositeSharedBodyFeature,⟨rfl,rfl,rfl⟩,
    compositeII39LocalProjectionSurvivesSelectiveExternalExplanationRepair.2.2.2.2.1,
    compositeCommonSeedAdequate,compositeV29V30WithDistinctSelfAndOwnBodyIdeas.2.1,?_,?_⟩
  · intro nonessential
    exact nonessential (4 : Nat) featureOwnBody (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩)
  · intro separate
    exact compositeII37BodySeparabilityIsAbsent (separate (4 : Nat) featureOwnBody)

/-- Restrict only the attribute-concept content of the actual
primary idea. Keep the body and the qualified formal cause. -/
def ii45ContentWithoutPrimaryAttribute (i : IdeaCoordinate) (a : Nat) : Prop :=
  compositeEssenceLaws.involvesAttributeConcept i a ∧
    ¬ (i = (Sum.inl 4 : IdeaCoordinate) ∧ a = (1 : Nat))

theorem compositeII45QualifiedCauseAloneDoesNotDeterminePrimaryAttributeContent :
    let i := (Sum.inl 4 : IdeaCoordinate)
    featureConceptualEdgeBase.ideatum i = .existence (4 : Nat) ∧
    compositeEssenceLaws.representsActualEssence i (4 : Nat) ∧
    featureConceptualEdgeEpisode.formalCauseAsAttribute (0 : Nat) (1 : Nat) (.existence (4 : Nat)) ∧
    featureConceptualEdgeBase.dependsForKnowledge (.existence (4 : Nat)) (0 : Nat) ∧
    compositeEssenceLaws.involvesAttributeConcept i (1 : Nat) ∧
    ¬ ii45ContentWithoutPrimaryAttribute i (1 : Nat) := by
  dsimp only
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have finite := taggedFinite 4 (by decide)
  obtain ⟨a,_,xa,formal,content,_⟩ := compositeC.II45 compositeEssenceLaws
    (0 : Nat) (4 : Nat) (Sum.inl 4) hg finite rfl
  have a1 : a = (1 : Nat) := xa.2
  subst a
  have scope := compositeC.toThroughII.I.property.b18ActualEffectInIntellectScope
    (0 : Nat) (4 : Nat) hg finite.1 (by change (4 : Nat) ≠ 0; decide)
  have cause := EthicaPartI.Extended.I16c1 compositeC.toThroughII.I (0 : Nat) hg (4 : Nat) scope
  have dep := (EthicaPartI.Core.A4 compositeC.toThroughII.I.val (0 : Nat) (.existence (4 : Nat)) cause).1
  obtain ⟨g,gg,_,sits,_⟩ := EthicaPartI.Extended.I15 compositeC.toThroughII.I
  have g0 : g = (0 : Nat) := gg.1.1
  subst g
  obtain ⟨_,_,_,_,essence⟩ := compositeEssenceLaws.b45ActualModeHasAttributedEssenceIdea
    (0 : Nat) (4 : Nat) (Sum.inl 4) hg finite rfl (sits (4 : Nat) finite.1).1
  exact ⟨rfl,essence,formal,dep,content,fun wrong => wrong.2 ⟨rfl,rfl⟩⟩

theorem compositeII45ExactAttributeBridgeFailsInRestrictedConceptReading :
    ¬ ∃ Q : EssenceInvolvementBridges featureConceptualEdgeEpisode,
      (∀ i x, Q.representsActualEssence i x ↔ compositeEssenceLaws.representsActualEssence i x) ∧
      (∀ i a, Q.involvesAttributeConcept i a ↔ ii45ContentWithoutPrimaryAttribute i a) := by
  rintro ⟨Q,essence,content⟩
  have f := compositeII45QualifiedCauseAloneDoesNotDeterminePrimaryAttributeContent
  exact f.2.2.2.2.2 ((content _ _).mp
    (Q.b45KnowledgeOfEffectUnderAttributeInvolvesAttribute (0 : Nat) (4 : Nat) (1 : Nat) (Sum.inl 4)
      f.1 ((essence _ _).mpr f.2.1) f.2.2.1 f.2.2.2.1))

/-- Retain the actual feature for body 4 and external body 120,
but no longer count a registered part 108 as bearing that feature. -/
def ii46FeatureRestrictedAwayFromPart : CommonalityVocabulary featureConceptualEdgeEpisode where
  hasFeature a x := compositeCommon.hasFeature a x ∧ x ≠ (108 : Nat)
  partOf := compositeCommon.partOf
  featureConceivedWhenBearerIs a x w has adm avail :=
    compositeCommon.featureConceivedWhenBearerIs a x w has.1 adm avail

theorem compositeII46WholeAndPartInvolvementDoesNotGiveOneSharedFeature :
    compositeEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 4) (0 : Nat) ∧
    compositeEssenceLaws.involvesEternalInfiniteDivineEssence (Sum.inl 108) (0 : Nat) ∧
    (∀ x, localBodies4And120 x → ii46FeatureRestrictedAwayFromPart.hasFeature (4 : Nat) x) ∧
    ii46FeatureRestrictedAwayFromPart.partOf (108 : Nat) (4 : Nat) ∧
    ¬ CommonInFamily featureConceptualEdgeEpisode ii46FeatureRestrictedAwayFromPart localBodies4And120 (4 : Nat) := by
  have hg : featureConceptualEdgeBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have whole := compositeActualII45ToII47DivineAspect.2.1
  obtain ⟨_,_,_,_,_,part⟩ := compositeC.II45 compositeEssenceLaws
    (0 : Nat) (108 : Nat) (Sum.inl 108) hg (taggedFinite 108 (by decide)) rfl
  have onWhole (x : Nat) (member : localBodies4And120 x) :
      ii46FeatureRestrictedAwayFromPart.hasFeature (4 : Nat) x := by
    refine ⟨compositeSharedBodyFeature.1 x member.1,?_⟩
    rcases member.2 with eq | eq
    · exact fun bad => (by decide : (4 : Nat) ≠ 108) (eq.symm.trans bad)
    · exact fun bad => (by decide : (120 : Nat) ≠ 108) (eq.symm.trans bad)
  have partOf : ii46FeatureRestrictedAwayFromPart.partOf (108 : Nat) (4 : Nat) := .inr ⟨rfl,.inl rfl⟩
  have own : localBodies4And120 (4 : Nat) := ⟨featureOwnBody,.inl rfl⟩
  refine ⟨whole,part,onWhole,partOf,?_⟩
  intro common
  have has := (common.2 (4 : Nat) (108 : Nat) own partOf).mpr (onWhole 4 own)
  exact has.2 rfl

theorem compositeII46ExactPartWholeBridgeFailsInRestrictedCommonVocabulary :
    ¬ ∃ K : CommonNotionBridges featureConceptualEdgeEpisode ii46FeatureRestrictedAwayFromPart compositeAffection,
      ∃ D : DivineKnowledgeBridges featureConceptualEdgeEpisode compositeEssenceLaws
        ii46FeatureRestrictedAwayFromPart compositeAffection K,
      D.divineEssenceFeature (0 : Nat) = (4 : Nat) := by
  rintro ⟨K,D,tag⟩
  have old := compositeII46WholeAndPartInvolvementDoesNotGiveOneSharedFeature
  have global := D.b46EssenceIsCommonAtBothScales (0 : Nat) (Sum.inl 4) old.1
  rw [tag] at global
  exact old.2.2.2.2 ⟨fun x hx => global.1 x hx.1,fun x p hx hp => global.2 x p hx.1 hp⟩

/-- In this actual case the already perceived affection idea can
itself be used as the existence-tagged II.45 input to II.46. -/
theorem compositeII47ActualAffectionPerceptSuppliesItsOwnII45Input :
    let i := (Sum.inl 8 : IdeaCoordinate)
    let k := (Sum.inr 4 : IdeaCoordinate)
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧
    featureConceptualEdgeBase.ideatum i = .existence (8 : Nat) ∧
    ¬ featureConceptualEdgeEpisode.primaryIdeaFor i (3 : Nat) ∧
    compositeEssenceLaws.involvesEternalInfiniteDivineEssence i (0 : Nat) ∧
    compositeNotion.isIdeaOfFeature k (compositeDivineKnowledge.divineEssenceFeature (0 : Nat)) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧
    featureConceptualEdgeEpisode.AdequateIdea k := by
  dsimp only
  have base := compositeII39LocalProjectionSurvivesSelectiveExternalExplanationRepair
  have ext := compositeBodyAt 120 (by decide) rfl
  obtain ⟨divine,k,feature,seen,adequate⟩ :=
    compositeC.II46 compositeMotion compositeInteraction compositeAffection compositeEssenceLaws
      compositeCommon compositeNotion compositeDivineKnowledge (0 : Nat) (8 : Nat) (3 : Nat)
      (4 : Nat) (120 : Nat) true (Sum.inl 8) (Sum.inl 8)
      (mixedGodAt (O := Bool)) (taggedFinite 8 (by decide)) rfl featureOwnBody ext
      base.1 base.2.1 base.2.2.1
  have eq : k = (Sum.inr 4 : IdeaCoordinate) := feature.1
  subst k
  exact ⟨base.2.2.1,rfl,fun primary => (by decide : (8 : Nat) ≠ 4) (Sum.inl.inj primary.1),
    divine,feature,seen,adequate⟩

/-- The same distinct formal predecessor determines both tested
operation coordinates of the same primary idea in this carrier.
Determination rules out lack of a determiner, not the other coordinate. -/
theorem compositeII48SameFormalDeterminerDoesNotSelectOneOperation :
    let i := (Sum.inl 4 : IdeaCoordinate)
    let p := (Sum.inl 6 : IdeaCoordinate)
    featureConceptualEdgeEpisode.primaryIdeaFor i (3 : Nat) ∧
    featureConceptualEdgeBase.ideatum i = .existence (4 : Nat) ∧
    featureConceptualEdgeEpisode.ideaMode p ≠ featureConceptualEdgeEpisode.ideaMode i ∧
    featureConceptualEdgeBase.causes (featureConceptualEdgeEpisode.ideaMode p)
      (.existence (featureConceptualEdgeEpisode.ideaMode i)) ∧
    (∀ o : Bool, featureConceptualEdgeBase.DeterminateIn featureConceptualEdgeBase.actualCase
      (featureConceptualEdgeEpisode.ideaMode i) o ∧
      featureConceptualEdgeBase.determinesThis (featureConceptualEdgeEpisode.ideaMode p)
        (featureConceptualEdgeEpisode.ideaMode i) o) ∧
    ¬ featureConceptualEdgeBase.causes (6 : Nat) (.existence (4 : Nat)) := by
  dsimp only
  have nonedge := compositeII09FormalPredecessorNotII07Edge
  exact ⟨⟨rfl,rfl⟩,rfl,nonedge.1.1,nonedge.1.2.1,
    fun _ => ⟨trivial,.inr ⟨by decide,rfl⟩⟩,nonedge.2.1⟩

/-- The restricted judgment relation explicitly names its bearer
concept. It does not quantify over all modes with the same D2 profile. -/
def ii49JudgmentAtConcept {h : Nat} (v : Nat) (a : PerceivedConceptualAct h) : Prop :=
  v = a.formalMode

theorem ii49RestrictedConstitutiveJudgmentIsUnique {h : Nat} (a : PerceivedConceptualAct h) :
    ∃ v : Nat, ii49JudgmentAtConcept v a ∧
      ∀ w, ii49JudgmentAtConcept w a → w = v :=
  ⟨a.formalMode,rfl,fun _ same => same⟩

theorem compositeII49ScopedConstitutiveJudgmentDoesNotTransferThroughD2 :
    ii49JudgmentAtConcept (104 : Nat) compositeII49FirstAct ∧
    ii49JudgmentAtConcept (106 : Nat) compositeII49SecondAct ∧
    featureConceptualEdgeEpisode.EssentialByDoubleDependence
      compositeII49FirstAct.formalMode compositeII49SecondAct.formalMode ∧
    ¬ ii49JudgmentAtConcept (104 : Nat) compositeII49SecondAct ∧
    ¬ ∃ v : Nat, ii49JudgmentAtConcept v compositeII49FirstAct ∧
      ii49JudgmentAtConcept v compositeII49SecondAct := by
  refine ⟨rfl,rfl,compositeII49TwoDistinctActsInSameSubject.1,?_,?_⟩
  · exact (by decide : (104 : Nat) ≠ 106)
  · rintro ⟨v,first,second⟩
    exact compositeII49TwoDistinctActsInSameSubject.2
      ((compositeII49ScopedConceptIndividuation (3 : Nat) compositeII49FirstAct compositeII49SecondAct).mp
        (first.symm.trans second))

def ii49cScopedWillModes (h v : Nat) : Prop :=
  ∃ a : PerceivedConceptualAct h, ii49JudgmentAtConcept v a

def ii49cScopedIntellectModes (h v : Nat) : Prop :=
  ∃ i, featureConceptualEdgeEpisode.IdeaOfMind i h ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea h i ∧
    v = featureConceptualEdgeEpisode.ideaMode i

theorem ii49cScopedModeCollectionsAgree (h : Nat) :
    ii49cScopedWillModes h = ii49cScopedIntellectModes h := by
  funext v
  apply propext
  exact ⟨fun ⟨a,eq⟩ => ⟨a.concept,a.conceptual,a.accessible,eq⟩,
    fun ⟨i,concept,seen,eq⟩ => ⟨⟨i,concept,seen⟩,eq⟩⟩

theorem compositeII49cUnperceivedPrimaryModeIsOutsideScopedEquality :
    featureConceptualEdgeEpisode.IdeaOfMind (Sum.inl 4) (3 : Nat) ∧
    featureConceptualEdgeEpisode.primaryIdeaFor (Sum.inl 4) (3 : Nat) ∧
    ¬ ii49cScopedWillModes (3 : Nat) (featureConceptualEdgeEpisode.ideaMode (Sum.inl 4)) := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  rintro ⟨a,eq⟩
  have same := occurrenceModeInjective (show occurrenceMode (Sum.inl 4) = occurrenceMode a.concept from eq)
  have seen := a.accessible
  rw [←same] at seen
  exact compositeActualII22ProperReflection.2.2.1 seen

/-- Keep the same image and the same globally perceived correction.
Compare whether the correction actually enters this presentation. -/
theorem compositeII49ScholiumCorrectiveAccessDoesNotFixTheResponse :
    let bare : JointPresentationContext := ⟨[],none⟩
    let corrected : JointPresentationContext := ⟨[Sum.inl 120],none⟩
    correctionPerceivedButJudgmentUnchanged.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 120) ∧
    compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) true ∧
    (∀ i ∈ corrected.conjoined,
      correctionPerceivedButJudgmentUnchanged.perceivesOccurrenceIdea (3 : Nat) i) ∧
    ContextualReading bare .positive ∧ ContextualReading corrected .negative ∧
    ¬ ContextualReading corrected .positive := by
  dsimp only
  have seen := compositeII35SameFalsePresentationWithPerceivedCorrection.2.1
  have context := compositeII49ScholiumThreeContexts
  refine ⟨seen,compositeActualFalsePresence.1,?_,context.1,context.2.2.1,context.2.2.2.1⟩
  intro i mem
  exact (List.mem_singleton.mp mem).symm ▸ seen

/-- The present agency interface admits more than one origin for
a mental action. Uniqueness of an origin is not used by III.1. -/
theorem compositeIII01SameActionAdmitsTwoAdequateConceptualOrigins :
    let i := (Sum.inr 4 : IdeaCoordinate)
    let k := (Sum.inr 6 : IdeaCoordinate)
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) k ∧
    featureConceptualEdgeEpisode.AdequateIdea i ∧ featureConceptualEdgeEpisode.AdequateIdea k ∧
    i ≠ k ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) i (106 : Nat) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) k (106 : Nat) ∧
    compositeAffect.Acts (3 : Nat) (106 : Nat) := by
  dsimp only
  have src := compositeActualII45ToII47DivineAspect.2.2.2.1
  have out := compositeActualII39II40CommonNotion.2.2
  obtain ⟨e,fromOut⟩ := (compositeThroughIIIAgency.III01 (3 : Nat) (Sum.inr 6) rfl trivial out.1).1
  have intact := (compositeAdequacyIffNotFragmentary _).mp out.2
  obtain ⟨f,formal,realization⟩ := fromOut
  have e106 : e = (106 : Nat) := (realization.2.2.resolve_right (fun other => intact other.1)).2
  subst e
  exact ⟨src,out.1,compositeCommonSeedAdequate,out.2,
    fun eq => (by decide : (4 : Nat) ≠ 6) (Sum.inr.inj eq),
    compositeCommonInputRealizesAction,⟨f,formal,realization⟩,
    compositeActualII40AndIII01Scope.2.1⟩

/-- Direct constitution/representation of the person's actual body
does not by itself supply either cross-attribute determination. -/
theorem compositeIII02DirectOwnBodyIsNotCrossAttributeDetermination :
    let i : IdeaCoordinate := Sum.inl 4
    featureConceptualEdgeEpisode.primaryIdeaFor i (3 : Nat) ∧
    featureConceptualEdgeEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    featureConceptualEdgeBase.ideatum i = .existence (4 : Nat) ∧
    featureConceptualEdgeEpisode.ideaMode i ≠ (4 : Nat) ∧
    ¬ compositeAttributeDetermination.bodyDeterminesThinking (4 : Nat) i ∧
    ¬ compositeAttributeDetermination.thinkingDeterminesBody i (4 : Nat) true := by
  dsimp only
  have primary := featureJointII13ActualDistinctIdea
  have representation := compositeC.toThroughII.representedBodyAndIdeaModeStayDistinct compositeAttributeDetermination
    (4 : Nat) (Sum.inl 4) featureOwnBody trivial trivial rfl
  have excluded := compositeC.toThroughII.III02 compositeAttributeDetermination
    (4 : Nat) (Sum.inl 4) true featureOwnBody trivial trivial
  exact ⟨primary.2.1,primary.1,representation.1,representation.2,excluded.1,excluded.2⟩

/-- Origin selection does not affect the classification of one
actual effect when both traces qualify in the same mental scope.
No origin-existence or origin-uniqueness claim is used. -/
theorem iii03AgreementOnSameEffectAmongActualOrigins
    (F : EthicaClosed.ThroughIIIAgency)
    (h e : F.M.Thing) (i j : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seenI : F.N.perceivesOccurrenceIdea h i)
    (seenJ : F.N.perceivesOccurrenceIdea h j)
    (originI : F.agency.causedThroughIdea h i e)
    (originJ : F.agency.causedThroughIdea h j e) :
    (F.N.AdequateIdea i ↔ F.N.AdequateIdea j) := by
  have ith := (F.III03AtEachActualOrigin h e i human actual seenI originI).1
  have jth := (F.III03AtEachActualOrigin h e j human actual seenJ originJ).1
  exact ith.symm.trans jth

theorem compositeIII03TwoAdequateOriginsButNoFragmentaryOriginForSameAct :
    let i := (Sum.inr 4 : IdeaCoordinate)
    let k := (Sum.inr 6 : IdeaCoordinate)
    i ≠ k ∧ compositeScopedAgency.causedThroughIdea (3 : Nat) i (106 : Nat) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) k (106 : Nat) ∧
    ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 8) (106 : Nat) := by
  dsimp only
  have c := compositeIII01SameActionAdmitsTwoAdequateConceptualOrigins
  dsimp only at c
  refine ⟨c.2.2.2.2.1,c.2.2.2.2.2.1,c.2.2.2.2.2.2.1,?_⟩
  intro origin
  have eq := iii03AgreementOnSameEffectAmongActualOrigins
    compositeThroughIIIAgency (3 : Nat) (106 : Nat) (Sum.inr 4) (Sum.inl 8)
    rfl trivial c.1 compositeActualII22ProperReflection.1 c.2.2.2.2.2.1 origin
  exact (compositeAdequacyIffNotFragmentary _).mp (eq.mp c.2.2.1) (.inr rfl)

/-- The outside in III.4 is relative to the destroyed thing,
not a move to a second attribute. The two registers stay separate. -/
theorem compositeIII04ExternalDestructionIsWithinOneAttribute :
    featureConceptualEdgeBase.ofAttribute (120 : Nat) (1 : Nat) ∧
    featureConceptualEdgeBase.ofAttribute (124 : Nat) (1 : Nat) ∧
    compositePersistenceLaws.destructionByTime (124 : Nat) (120 : Nat) true ∧
    ¬ compositeConatus.remainsWithin (124 : Nat) (120 : Nat) := by
  have episode := compositeActualIII04ToIII08PersistentBodyAndTerminatedStimulus
  have kill := episode.2.2.2.2.1
  exact ⟨⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨kill,rfl⟩,
    compositeThroughIIIPersistence.III04 (120 : Nat) (124 : Nat) trivial kill⟩

/-- Keep usefulness, actual body, and absence of harm; remove only
the known-usefulness evidence for one subject/target. IV.D1 still
defines Good but the neutral case need not exclude actual utility.
This comparison does not assert the later IV bridges in the variant. -/
def iv31WithoutCertaintyAtOwnBody : EthicaPartIV.Vocabulary compositeAffect :=
  { compositeEthicalVocabulary with
    certainlyKnowsUseful := fun (h x : Nat) =>
      compositeEthicalVocabulary.certainlyKnowsUseful h x ∧ ¬ (h = 3 ∧ x = 4) }

theorem compositeIV31D1DoesNotExcludeUncertifiedPreservation :
    iv31WithoutCertaintyAtOwnBody.usefulTo (3 : Nat) (4 : Nat) ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (4 : Nat) ∧
    compositeConatus.tendsToPersist (4 : Nat) ∧
    ¬ iv31WithoutCertaintyAtOwnBody.Good (3 : Nat) (4 : Nat) ∧
    ¬ iv31WithoutCertaintyAtOwnBody.Bad (3 : Nat) (4 : Nat) := by
  have good := compositeActualOwnBodyHelpful
  have preserved := compositeActualIII04ToIII08PersistentBodyAndTerminatedStimulus
  refine ⟨good.1,preserved.2.2.1,preserved.1,
    fun g => g.2.2 ⟨rfl,rfl⟩,
    ?_⟩
  rintro ⟨_,_,impossible,_⟩
  exact impossible

/-- The body's actual proper-part relation supplies a substantive
alternative to an equality-only co-occurrence predicate. -/
def iii05CooccurrenceOfActualBodyParts : EthicaPartIII.ConatusVocabulary compositeAffect :=
  { compositeConatus with
    cooccursInBearer := fun (x y b : Nat) => compositeParts.bodyPartOf x b ∧ compositeParts.bodyPartOf y b }

theorem compositeIII05TwoPartsAndDestructionDoNotDestroyWhole :
    compositeParts.bodyPartOf (116 : Nat) (4 : Nat) ∧
    compositeParts.bodyPartOf (112 : Nat) (4 : Nat) ∧
    compositeConatus.remainsWithin (116 : Nat) (4 : Nat) ∧
    compositeConatus.destroys (116 : Nat) (112 : Nat) ∧
    ¬ compositeConatus.destroys (116 : Nat) (4 : Nat) ∧
    ¬ Nonempty iii05CooccurrenceOfActualBodyParts.ConatusBridges := by
  have x : compositeParts.bodyPartOf (116 : Nat) (4 : Nat) := ⟨rfl,.inr (.inr rfl)⟩
  have y : compositeParts.bodyPartOf (112 : Nat) (4 : Nat) := ⟨rfl,.inr (.inl rfl)⟩
  have within : compositeConatus.remainsWithin (116 : Nat) (4 : Nat) := .inr ⟨rfl,.inr rfl⟩
  have hit : compositeConatus.destroys (116 : Nat) (112 : Nat) := ⟨by decide,(by decide : (112 : Nat) ≠ 4),(by decide : (112 : Nat) ≠ 8),rfl⟩
  have notHit : ¬ compositeConatus.destroys (116 : Nat) (4 : Nat) :=
    fun kill => compositeThroughIIIPersistence.III04 (4 : Nat) (116 : Nat) trivial kill within
  refine ⟨x,y,within,hit,notHit,?_⟩
  rintro ⟨R⟩
  exact notHit (R.b05CooccurringDestroyerWouldDestroyFromWithin
    (116 : Nat) (112 : Nat) (4 : Nat) hit ⟨x,y⟩).2.2

/-- The very individual's opposition and actual conatus coexist
with its later absence. Opposition is not efficacy against the cause. -/
theorem compositeIII06OppositionDoesNotPreventActualLaterAbsence :
    compositeConatus.tendsToPersist (120 : Nat) ∧
    compositeConatus.opposes (120 : Nat) (124 : Nat) ∧
    compositePersistenceLaws.destructionByTime (124 : Nat) (120 : Nat) true ∧
    featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase false (120 : Nat) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (120 : Nat) := by
  let F := compositeThroughIIIPersistence
  have known := compositeActualIII04ToIII08PersistentBodyAndTerminatedStimulus
  have kill := known.2.2.2.2.1
  have finite := taggedFinite 120 (by decide)
  have oppose := F.conatusLaws.b06RepelsWhatWouldDestroy (120 : Nat) (124 : Nat) finite.1 kill
    (F.III04 (120 : Nat) (124 : Nat) finite.1 kill)
    (F.III05 (124 : Nat) (120 : Nat) kill)
  exact ⟨F.III06 (120 : Nat) finite,oppose,⟨kill,rfl⟩,.inl (.inr rfl),known.2.2.2.1⟩

/-- Apply the same III.8 rule to body 4 and to the lost stimulus 120:
there is no intrinsic endpoint for either, but only the former
satisfies the no-destroyer premise for the two selected times. -/
theorem compositeIII08SameUnlimitedEndRuleDifferentActualSurvival :
    let w := featureConceptualEdgeBase.actualCase
    (∀ t, ¬ compositePersistenceLaws.intrinsicTerminationAt (4 : Nat) t) ∧
    (∀ t, ¬ compositePersistenceLaws.intrinsicTerminationAt (120 : Nat) t) ∧
    featureConceptualEdgeBase.existsAtTime w true (4 : Nat) ∧
    (∃ c, ¬ compositeConatus.remainsWithin c (120 : Nat) ∧
      compositeConatus.destroys c (120 : Nat) ∧
      compositePersistenceLaws.destructionByTime c (120 : Nat) true) ∧
    ¬ featureConceptualEdgeBase.existsAtTime w true (120 : Nat) := by
  dsimp only
  let F := compositeThroughIIIPersistence
  have body := F.III08 (4 : Nat) (taggedFinite 4 (by decide))
  have cue := F.III08 (120 : Nat) (taggedFinite 120 (by decide))
  have episode := compositeIII06OppositionDoesNotPreventActualLaterAbsence
  have kill := episode.2.2.1.1
  have anywhere : ¬ ∃ c, ¬ compositeConatus.remainsWithin c (4 : Nat) ∧
      compositeConatus.destroys c (4 : Nat) ∧
      compositePersistenceLaws.destructionByTime c (4 : Nat) true := by
    rintro ⟨_,_,bad,_⟩
    exact bad.2.1 rfl
  have stays := body.2 _ false true featureExtendedI.property.b13ActualCaseAdmissible
    (.inl rfl) (.inr (.inl rfl)) anywhere
  exact ⟨body.1,cue.1,stays,⟨(124 : Nat),F.III04 (120 : Nat) (124 : Nat) trivial kill,kill,episode.2.2.1⟩,
    episode.2.2.2.2⟩

/-- III.7 identifies essence and effort effect scopes for each
individual, not the two profiles of a mind and its body. -/
theorem compositeIII07PairedMindBodyDoNotShareEffectProfile :
    featureConceptualEdgeEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    compositeConatus.SameOperativeProfile (3 : Nat) ∧
    compositeConatus.SameOperativeProfile (4 : Nat) ∧
    compositeConatus.effectOfPersistence (3 : Nat) (106 : Nat) ∧
    compositeConatus.effectOfPersistence (4 : Nat) (108 : Nat) ∧
    ¬ compositeConatus.effectOfPersistence (4 : Nat) (106 : Nat) := by
  let F := compositeThroughIIIPersistence
  have mental := (F.III07 (3 : Nat) (taggedFinite 3 (by decide))).1
  have bodily := (F.III07 (4 : Nat) (taggedFinite 4 (by decide))).1
  have bodilyEffect : compositeConatus.effectOfActualEssence (4 : Nat) (108 : Nat) :=
    .inr ⟨rfl,.inr ⟨by decide,rfl⟩⟩
  refine ⟨featureJointII13ActualDistinctIdea.1,mental,bodily,compositeActual106Persists,
    (bodily (108 : Nat)).mp bodilyEffect,?_⟩
  intro h
  have eq := scopedFiniteNatureCannotCross 4 106 (by decide) ((bodily (106 : Nat)).mpr h)
  exact (by decide : (1 : Nat) ≠ 2) eq

/-- Keep the actual self-awareness of III.9 and the perception
that carries it. Direct knowledge of the body and identification
of an external contributor are not thereby added. -/
theorem compositeIII09EffortAwarenessDoesNotFixExternalOrigin :
    compositeAwareness.awareOfPersistence (3 : Nat) ∧
    compositeAwareness.tendsQuaIdea (3 : Nat) (Sum.inl 8) ∧
    (¬ featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 8)) ∧
    ¬ featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 4) ∧
    ¬ compositeOwnBodyKnowledge.directBodyKnowledge (3 : Nat) (4 : Nat) ∧
    (∃ e f : Nat, e ≠ f ∧ compositeC.CorrelatesObservedEpisode compositeAffectionLayer
      (3 : Nat) (Sum.inl 8) (4 : Nat) e ∧ compositeC.CorrelatesObservedEpisode compositeAffectionLayer
      (3 : Nat) (Sum.inl 8) (4 : Nat) f) := by
  have aware := compositeActualIII09EffortAcrossIdeaKinds
  have observed := compositeII16c2OwnCoordinateIdentifiedNotDirectlyKnown
  exact ⟨aware.1,aware.2.1,featureProjectionFromThisAffection.1,
    compositeActualII22ProperReflection.2.2.1,observed.2.2,observed.2.1⟩

/-- Admit an idea of the second body's actual external destroyer.
Update perception, qua-minded presence, and sensing of its bodily
target together. No internal co-occurrence is inserted. -/
def iii10PerceivesTheExternalDestroyer : EthicaPartII.Vocabulary featureConceptualEdgeBase :=
  { dualCausalOccurrenceVocabulary with
    divineIdeaQuaMind i (h : Nat) := dualCausalOccurrenceVocabulary.divineIdeaQuaMind i h ∨
      (h = 107 ∧ i = (Sum.inl 116 : IdeaCoordinate))
    perceivesOccurrenceIdea (h : Nat) i := dualCausalOccurrenceVocabulary.perceivesOccurrenceIdea h i ∨
      (h = 107 ∧ i = (Sum.inl 116 : IdeaCoordinate))
    sensesOrPerceives (h x : Nat) := dualCausalOccurrenceVocabulary.sensesOrPerceives h x ∨
      (h = 107 ∧ x = 116) }

theorem compositeIII10CoreWithPerceivedExternalDestroyer :
    iii10PerceivesTheExternalDestroyer.CoreLaws := by
  let C := dualCausalOccurrenceCore
  refine ⟨C.d2,C.d3,C.d5,C.d6,C.a1,C.a2,C.a3,C.a4,?_⟩
  intro h x human singular seen
  rcases seen with prior | ⟨_,same⟩
  · exact C.a5 h x human singular prior
  · subst x
    exact .inl (compositeBodyAt 116 (by decide) rfl)

theorem compositeIII10ActualDestroyerCanBePerceivedWithoutCooccurrence :
    iii10PerceivesTheExternalDestroyer.CoreLaws ∧
    (∀ h i, iii10PerceivesTheExternalDestroyer.perceivesOccurrenceIdea h i ↔
      iii10PerceivesTheExternalDestroyer.divineIdeaQuaMind i h) ∧
    iii10PerceivesTheExternalDestroyer.directMindObject (107 : Nat) (112 : Nat) ∧
    iii10PerceivesTheExternalDestroyer.perceivesOccurrenceIdea (107 : Nat) (Sum.inl 116) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 116) = .existence (116 : Nat) ∧
    compositeConatus.destroys (116 : Nat) (112 : Nat) ∧
    ¬ compositeConatus.remainsWithin (116 : Nat) (112 : Nat) ∧
    compositeConatus.Contraries (116 : Nat) (112 : Nat) := by
  have hit : compositeConatus.destroys (116 : Nat) (112 : Nat) :=
    ⟨by decide,(by decide : (112 : Nat) ≠ 4),(by decide : (112 : Nat) ≠ 8),rfl⟩
  exact ⟨compositeIII10CoreWithPerceivedExternalDestroyer,fun _ _ => Iff.rfl,
    .inr ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,rfl,hit,
    compositeThroughIIIPersistence.III04 (112 : Nat) (116 : Nat) trivial hit,
    compositeThroughIIIPersistence.III05 (116 : Nat) (112 : Nat) hit⟩
/-- Change the two observed thinking-capacity values only, leaving
bodily power, causality and the Part II perception structure fixed. -/
def iii11UncoupledThinkingCapacity : EthicaPartIII.Vocabulary featureConceptualEdgeEpisode :=
  { compositeAffect with
    capacityAt := fun (x : Nat) (t : Bool) =>
      if x = 3 then compositeAffect.capacityAt x (!t)
      else compositeAffect.capacityAt x t }

theorem compositeIII11SameActualOperationPermitsOppositePowerDirection :
    featureConceptualEdgeEpisode.CoreLaws ∧
    featureConceptualEdgeBase.causes (120 : Nat) (.operation (4 : Nat) true) ∧
    featureConceptualEdgeEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) true ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    iii11UncoupledThinkingCapacity.Acts (3 : Nat) (106 : Nat) ∧
    (iii11UncoupledThinkingCapacity.capacityAt (4 : Nat) false <
      iii11UncoupledThinkingCapacity.capacityAt (4 : Nat) true) ∧
    (iii11UncoupledThinkingCapacity.capacityAt (3 : Nat) true <
      iii11UncoupledThinkingCapacity.capacityAt (3 : Nat) false) := by
  exact ⟨featureRepairedPartIICore,compositeActualIII02NoCrossDetermination.1,
    compositeOperation120.represents,compositeOperation120.accessible,
    compositeActualII40AndIII01Scope.2.1,
    (by change (4 : Nat) < 5; decide),(by change (3 : Nat) < 4; decide)⟩

#print axioms compositeIII11SameActualOperationPermitsOppositePowerDirection

/-- A factual change of the presentation predicate is not an
intentional act of imagining the surviving alternative. -/
theorem compositeIII12III13BlockingAndSeekingAreSeparate :
    compositeFavorableImageEffort (3 : Nat) (4 : Nat) (120 : Nat) true true ∧
    ¬ ImaginesAt compositeParts excludingBlockingImagination (3 : Nat) (120 : Nat) true ∧
    ImaginesAt compositeParts excludingBlockingImagination (3 : Nat) (108 : Nat) true ∧
    timedBlock (3 : Nat) (120 : Nat) true ∧
    ¬ compositePresentedEffort.seeksCounterimage (3 : Nat) (108 : Nat) true := by
  have blocked := compositeII17SameBlockMarkDifferentCessation
  have other : ImaginesAt compositeParts excludingBlockingImagination (3 : Nat) (108 : Nat) true :=
    ⟨Sum.inl 8,compositeOperation108.accessible,compositeOperation108.presented,
      fun bad => (by decide : (108 : Nat) ≠ 120) bad.2.1⟩
  exact ⟨compositeActualIII12AttractionToAbsentImage.1,blocked.2.2.1,other,blocked.1,
    fun seeks => (by decide : (108 : Nat) ≠ 7) seeks.1⟩

/-- Hold the two past experiences and the later recalled joy fixed,
without imposing its accompaniment by the initial neutral affect. -/
def iii14ExperiencesKeepingLaterJoy (h y : Nat) (t : Bool) : Prop :=
    compositeExperienced h y t ∧ ¬ (h = 3 ∧ y = 50 ∧ t = true)

theorem compositeIII14LearnedPairDoesNotMakeAffectRecallSymmetric :
    LearnedTogether compositeParts compositeImagination (4 : Nat) (108 : Nat) (120 : Nat) ∧
    iii14ExperiencesKeepingLaterJoy (3 : Nat) (50 : Nat) false ∧
    iii14ExperiencesKeepingLaterJoy (3 : Nat) (51 : Nat) false ∧
    iii14ExperiencesKeepingLaterJoy (3 : Nat) (51 : Nat) true ∧
    compositeImagination.remembersAt (3 : Nat) (108 : Nat) true ∧
    ¬ compositeImagination.remembersAt (3 : Nat) (120 : Nat) true ∧
    ¬ iii14ExperiencesKeepingLaterJoy (3 : Nat) (50 : Nat) true := by
  have swapped := compositeII18SameLaterPerceptDoesNotReverseRecall
  have later := compositeActualIII14III15RecalledJoy
  exact ⟨swapped.1,⟨⟨rfl,.inl rfl⟩,fun off => Bool.noConfusion off.2.2⟩,
    ⟨⟨rfl,.inr (.inl ⟨rfl,.inl rfl⟩)⟩,fun off => (by decide : (51 : Nat) ≠ 50) off.2.1⟩,
    ⟨later.1,fun off => (by decide : (51 : Nat) ≠ 50) off.2.1⟩,
    compositeActualDelayedTraceAndAssociation.2.2.2.2,swapped.2.2.2,
    fun exp => exp.2 ⟨rfl,rfl,rfl⟩⟩

/-- Direct and accidental roles apply to this object relative to
the particular affect, not to an object once for all. -/
theorem compositeIII15To17OneObjectHasTwoCauseRoles :
    compositeAttribution.elicited (3 : Nat) (108 : Nat) (51 : Nat) true ∧
    ¬ compositeAffectiveRecall.efficientSource (108 : Nat) (51 : Nat) ∧
    compositeAffectiveRecall.efficientSource (108 : Nat) (52 : Nat) ∧
    ¬ compositeAttribution.elicited (3 : Nat) (108 : Nat) (52 : Nat) true ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .sadness := by
  have both := compositeActualIII17SameObjectOpposedOrientations
  have joy := compositeActualIII14III15RecalledJoy.1
  refine ⟨⟨.inr rfl,rfl,joy⟩,?_,.inr ⟨rfl,rfl⟩,?_,both.1,both.2.1⟩
  · rintro (direct | sorrow)
    · exact (by decide : (108 : Nat) ≠ 120) direct.1
    · exact (by decide : (51 : Nat) ≠ 52) sorrow.2
  · intro mis
    exact (by decide : (52 : Nat) ≠ 51) mis.2.1

/-- In this fixture shared-cue joy does not select an object of
desire. Desire's appetite and awareness fields are independent. -/
theorem compositeIII15AccidentalJoyDoesNotSupplyDesireForItsCue :
    compositeAttribution.elicited (3 : Nat) (108 : Nat) (51 : Nat) true ∧
    compositeAffectiveRecall.Desire (3 : Nat) (120 : Nat) true ∧
    ¬ compositeAffectiveRecall.Desire (3 : Nat) (108 : Nat) true := by
  exact ⟨compositeIII15To17OneObjectHasTwoCauseRoles.1,
    ⟨⟨rfl,compositeActualIII14III15RecalledJoy.1⟩,
      ⟨rfl,compositeActualIII09EffortAcrossIdeaKinds.1⟩⟩,
    fun d => (by decide : (108 : Nat) ≠ 120) d.1.1⟩

/-- A comparison layer with all the old association and attribution laws,
but without the force equality for this pair. Polarity and orientation do not use that field. -/
def iii17WithoutForceEquality :
    EthicaClosed.ThroughIIIEmbodied.AffectAttribution
      compositeEmbodied compositeAffectionLayer compositeAffectiveRecall :=
  { compositeAttribution with equalForce := fun (h g b : Nat) (t : Bool) =>
      compositeAttribution.equalForce h g b t ∧ ¬ (h = 3 ∧ g = 51 ∧ b = 52 ∧ t = true) }

theorem compositeIII17SameOrientationsDoNotForceEqualMagnitude :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      iii17WithoutForceEquality (3 : Nat) (108 : Nat) true .joy ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      iii17WithoutForceEquality (3 : Nat) (108 : Nat) true .sadness ∧
    ¬ iii17WithoutForceEquality.equalForce (3 : Nat) (51 : Nat) (52 : Nat) true := by
  have old := compositeActualIII17SameObjectOpposedOrientations
  exact ⟨old.1,old.2.1,fun q => q.2 ⟨rfl,rfl,rfl,rfl⟩⟩

#print axioms compositeIII17SameOrientationsDoNotForceEqualMagnitude

/-- Hope/security comparison on two presentations of the same
actually specified image. Only uncertainty is varied; basic joy is
taken from the same checked affective episode, not inferred from a date. -/
def iii18HopeAt {h b e : Nat} {o t : Bool} {occ : CompositeOperationImage h b e o t}
    (v : CompositeDatedView occ) : Prop :=
  v.reference ≠ .present ∧ v.unresolved ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution h e t .joy

def iii18SecurityAt {h b e : Nat} {o t : Bool} {occ : CompositeOperationImage h b e o t}
    (v : CompositeDatedView occ) : Prop :=
  v.reference ≠ .present ∧ ¬ v.unresolved ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution h e t .joy

theorem compositeIII18SameFutureImageJoyWithHopeOrSecurity :
    ∃ a b : CompositeDatedView compositeOperation120,
      a.reference = .future ∧ b.reference = .future ∧
      a.isolatedOperation = b.isolatedOperation ∧
      iii18HopeAt a ∧ ¬ iii18HopeAt b ∧ iii18SecurityAt b := by
  let a : CompositeDatedView compositeOperation120 := ⟨.future,true,rfl,True⟩
  let b : CompositeDatedView compositeOperation120 := ⟨.future,true,rfl,False⟩
  have joy := compositeEmbodied.III15c compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution (3 : Nat) (120 : Nat) (51 : Nat) true .joy
    ⟨compositeActualIII14III15RecalledJoy.1,rfl⟩ compositeActualIII14III15RecalledJoy.2.1
  have future : EthicaPartIII.TimeReference.future ≠ .present := by intro eq; cases eq
  exact ⟨a,b,rfl,rfl,rfl,⟨future,trivial,joy⟩,fun no => no.2.1,⟨future,id,joy⟩⟩

def iii18FearAt {h b e : Nat} {o t : Bool} {occ : CompositeOperationImage h b e o t}
    (v : CompositeDatedView occ) : Prop :=
  v.reference ≠ .present ∧ v.unresolved ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution h e t .sadness

/-- Two affect orientations at the same future-directed, unresolved view
are different from a single scalar of net feeling. -/
theorem compositeIII18OneUnresolvedViewMaySupportHopeAndFear :
    ∃ v : CompositeDatedView compositeOperation108,
      v.reference = .future ∧ iii18HopeAt v ∧ iii18FearAt v := by
  let v : CompositeDatedView compositeOperation108 := ⟨.future,false,rfl,True⟩
  have future : EthicaPartIII.TimeReference.future ≠ .present := by intro eq; cases eq
  have old := compositeActualIII17SameObjectOpposedOrientations
  exact ⟨v,rfl,⟨future,trivial,old.1⟩,⟨future,trivial,old.2.1⟩⟩


def iii20WithAlternateExcludedPreservation :
    EthicaClosed.ThroughIIIEmbodied.PresentedFateLaws compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositePresentedPower compositePresentedEffort :=
  { compositePresentedFates with
    preservedImage := fun _ h e x t => e = (108 : Nat) ∧ x = (51 : Nat) ∧ compositeExperienced h x t
    b19PreservingImageSupportsTendency := fun _ _ _ _ _ p => p }

theorem compositeIII20DestructionRouteDoesNotFixReversePreservation :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .sadness ∧
    iii20WithAlternateExcludedPreservation.preservedImage .exclude (3 : Nat) (108 : Nat) (51 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    ¬ compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .sadness := by
  let h := compositeOperation108
  have both := compositeActualIII17SameObjectOpposedOrientations
  have loss := compositeActualIII19III20OneImageTwoResponseTokens.1
  have felt := compositeActualIII14III15RecalledJoy.1
  have joy := compositeEmbodied.III20Presented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort iii20WithAlternateExcludedPreservation
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (51 : Nat) false true rfl (taggedFinite 3 (by decide))
    (mixedGodAt (O := Bool)) h.own (compositeBodyAt 108 (by decide) rfl) h.bodily
    (fun bad => bad) both.2.1 ⟨loss,rfl,felt⟩
  exact ⟨both.2.1,⟨rfl,rfl,felt⟩,joy,fun sad =>
    EthicaClosed.ThroughIIIEmbodied.Direction.noConfusion (sad.2.symm.trans joy.2)⟩

theorem compositeIII23PreservationOppositionIsAnExtraBridge :
    ¬ EthicaClosed.ThroughIIIEmbodied.PresentedOpposingExclusion compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositePresentedPower compositePresentedEffort
      iii20WithAlternateExcludedPreservation := by
  intro B
  have occ := compositeOperation108
  have witness := compositeIII20DestructionRouteDoesNotFixReversePreservation
  obtain ⟨d,contra,effort⟩ := compositeEmbodied.hatedPresentedImageEffort
    compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    compositePresentedPower compositePresentedEffort iii20WithAlternateExcludedPreservation
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) false true rfl (taggedFinite 3 (by decide))
    (mixedGodAt (O := Bool)) occ.own (compositeBodyAt 108 (by decide) rfl) occ.bodily (fun no => no)
    witness.1
  have forced := B.b23PreservedImageHindersExclusion (3 : Nat) (108 : Nat) d (51 : Nat) true
    contra effort witness.2.1
  exact (by decide : (51 : Nat) ≠ 52) forced.2.1

theorem compositeIII22III24AttributionWithoutActualOtherAffect :
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (108 : Nat) ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (120 : Nat) ∧
    ¬ compositeAffectiveRecall.experienced (108 : Nat) (51 : Nat) true ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (120 : Nat) true .joy ∧
    ¬ compositeAffectiveRecall.efficientSource (120 : Nat) (51 : Nat) := by
  have picture := compositeActualIII21III23SocialDirectionInOneImage
  have attribution := compositeActualIII22III24SameAttributedThirdParty
  have timing := compositeActualDelayedTraceAndAssociation
  exact ⟨timing.2.2.1,timing.2.1,fun felt => (by decide : (108 : Nat) ≠ 3) felt.1,
    attribution.1 picture.2.2.1,attribution.2.2.1⟩

theorem compositeIII25III26BothEffortsWithoutActualContent :
    compositePredicatedEffort.affirmsOf (3 : Nat) (108 : Nat) (120 : Nat) true ∧
    compositePredicatedEffort.rejectsOf (3 : Nat) (108 : Nat) (120 : Nat) true ∧
    ImaginesAt compositeParts compositeImagination (3 : Nat) (120 : Nat) true ∧
    ¬ featureConceptualEdgeBase.existsAtTime featureConceptualEdgeBase.actualCase true (120 : Nat) := by
  have response := compositeActualIII25III26ResponseAndContentSeparate
  have stage := compositeActualDelayedTraceAndAssociation
  exact ⟨response.1,response.2.1,stage.2.2.2.1,stage.2.1⟩

theorem compositeIII27CorollaryChangesPriorNeutralityAtNextStage :
    compositeEmbodied.NoEarlierLoveOrHate compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (120 : Nat) false ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (120 : Nat) false .joy ∧
    ¬ compositeEmbodied.NoEarlierLoveOrHate compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (120 : Nat) true := by
  have prior := compositeNoStrictlyEarlierStageInRecordedModel 3 120
  have favor := compositeActualIII27EarlierNeutralityWithCurrentJoy.2.1
  refine ⟨prior,favor,?_⟩
  intro again
  exact (again false (.inl rfl) (fun absurd => Bool.noConfusion absurd)).1 favor


/-- Removing practical availability does not alter the earlier
occurrence, its affect, or the effort directed at its image. -/
def iii28PracticalAvailability (available : Prop) :
    EthicaClosed.ThroughIIIEmbodied.PresentedPracticalAim compositeEmbodied compositeAffectionLayer
      compositePresentedPower compositePresentedEffort where
  sameResultAvailable h e t := compositePresentedPracticalAim.sameResultAvailable h e t ∧ available
  aimsToProduce h e t := compositePresentedPracticalAim.aimsToProduce h e t ∧ available
  tendingTowardsAvailableResultSuppliesAim h e t tendency valid :=
    ⟨compositePresentedPracticalAim.tendingTowardsAvailableResultSuppliesAim h e t tendency valid.1,valid.2⟩

theorem compositeIII28EffortSurvivesWhenPracticalAvailabilityDoesNot :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (120 : Nat) false .joy ∧
    compositePresentedEffort.tendsTowardImage (3 : Nat) (120 : Nat) false ∧
    (iii28PracticalAvailability True).aimsToProduce (3 : Nat) (120 : Nat) false ∧
    ¬ (iii28PracticalAvailability False).sameResultAvailable (3 : Nat) (120 : Nat) false ∧
    ¬ (iii28PracticalAvailability False).aimsToProduce (3 : Nat) (120 : Nat) false := by
  have aim := compositeActualIII28AimNotLaterExistence.1
  exact ⟨compositeActualIII27EarlierNeutralityWithCurrentJoy.2.1,aim.2.2.2,
    ⟨aim,trivial⟩,fun no => no.2,fun no => no.2⟩

theorem compositeIII30SelfAttributionDoesNotSupplyEfficientSource :
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    compositeEarlierSelfAssessment.seesSelfAsCause (3 : Nat) (106 : Nat) (51 : Nat) false ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) false .joy ∧
    ¬ compositeAffectiveRecall.efficientSource (106 : Nat) (51 : Nat) := by
  obtain ⟨_,x,_,felt,ascribed⟩ := compositeActualIII30PriorDeedKeepsSelfAttributionScoped.1
  have item : x = (51 : Nat) := ascribed.2.2.1
  subst x
  refine ⟨compositeActualII40AndIII01Scope.2.1,ascribed,felt,?_⟩
  rintro (p | p)
  · exact (by decide : (106 : Nat) ≠ 120) p.1
  · exact (by decide : (106 : Nat) ≠ 108) p.1

/-- The reviewed project and the actor's experienced deed are
different coordinates; neither status can substitute for the other. -/
theorem compositeIII29III30ReviewedProjectIsNotThePerformedDeed :
    compositeEarlierReview.aimsAtAct (3 : Nat) (105 : Nat) false ∧
    ¬ compositeEarlierReview.aimsAtAct (3 : Nat) (106 : Nat) false ∧
    compositeEarlierSelfAssessment.performedIn (3 : Nat) (106 : Nat) false false ∧
    ¬ compositeEarlierSelfAssessment.performedIn (3 : Nat) (105 : Nat) false false := by
  refine ⟨compositeActualIII29AimForReviewedActNotAction.1,?_,
    ⟨rfl,rfl,rfl,rfl,compositeActualII40AndIII01Scope.2.1⟩,?_⟩
  · rintro ⟨_,_,_,wrong,_,_⟩
    exact (by decide : (106 : Nat) ≠ 105) wrong
  · intro wrong
    exact (by decide : (105 : Nat) ≠ 106) wrong.2.1


/-- The new attribution need not add another experienced joy.
Here the original and socially credited targets differ, but they
pick out the same actual joy and the same recorded signed weight. -/
theorem compositeIII31AddedAttributionCanUseOneJoy :
    compositeOldSupport featureConceptualEdgeBase.actualCase ∧
    compositeSocialSupport featureConceptualEdgeBase.actualCase ∧
    ∃ x, compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) x false .joy ∧
      compositeAffectiveRecall.attributesExternally (3 : Nat) (108 : Nat) x false ∧
      compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) x false ∧
      (∀ y, compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (3 : Nat) y false .joy → y = x) ∧
      ¬ compositeAffectiveRecall.efficientSource (120 : Nat) x := by
  have grounds := compositeActualIII31SocialReasonNoNewCase
  obtain ⟨x,felt,attributed⟩ := compositeActualIII27EarlierNeutralityWithCurrentJoy.2.1
  have x51 := compositeOnlyJoyToken 3 x false felt
  subst x
  exact ⟨grounds.1,grounds.2.1,(51 : Nat),felt,.inl ⟨.inr rfl,rfl,felt.1⟩,attributed,
    fun y fy => compositeOnlyJoyToken 3 y false fy,
    compositeActualIII27EarlierNeutralityWithCurrentJoy.2.2⟩

def iii32OutcomeAtComparison :
    EthicaClosed.ThroughIIIEmbodied.PresentedPracticalAim compositeEmbodied compositeAffectionLayer
      compositePresentedPower compositePresentedEffort where
  sameResultAvailable h v t := h = (3 : Nat) ∧ v = (120 : Nat) ∧ t = true
  aimsToProduce h v t := h = (3 : Nat) ∧ v = (120 : Nat) ∧ t = true ∧ compositePresentedEffort.tendsTowardImage h v t
  tendingTowardsAvailableResultSuppliesAim _ _ _ tendency ready := ⟨ready.1,ready.2.1,ready.2.2,tendency⟩

def iii32RemovalOutcome (link : Prop) :
    EthicaClosed.ThroughIIIEmbodied.PresentedRemovalMeaning compositeEmbodied compositeAffectionLayer
      compositePresentedPower compositePresentedEffort iii32OutcomeAtComparison where
  removalOutcome h v p t := h = (3 : Nat) ∧ v = (120 : Nat) ∧ p = (108 : Nat) ∧ t = true ∧ link
  aimsToRemove h p t := ∃ v, h = (3 : Nat) ∧ v = (120 : Nat) ∧ p = (108 : Nat) ∧ t = true ∧
    link ∧ iii32OutcomeAtComparison.aimsToProduce h v t
  removalMeansTargetsSameObject _ v _ _ meaning aim :=
    ⟨v,meaning.1,meaning.2.1,meaning.2.2.1,meaning.2.2.2.1,meaning.2.2.2.2,aim⟩

/-- The production aim, target, time and older exclusive booking
are held fixed. The exclusion step depends on whether this very
outcome is a means of removing the obstruction. -/
theorem compositeIII32RemovalNeedsTheOutcomeLink :
    compositeExclusiveAppointment (108 : Nat) (120 : Nat) false ∧
    iii32OutcomeAtComparison.aimsToProduce (3 : Nat) (120 : Nat) true ∧
    (iii32RemovalOutcome True).aimsToRemove (3 : Nat) (108 : Nat) true ∧
    ¬ (iii32RemovalOutcome False).aimsToRemove (3 : Nat) (108 : Nat) true := by
  have earlier := compositeActualIII32EarlierRivalBookingNotSameWindow.1
  have path := compositeActualIII19III20OneImageTwoResponseTokens
  have old := compositeActualIII17SameObjectOpposedOrientations
  have source : compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) (51 : Nat) true :=
    .inl ⟨.inl rfl,rfl,path.2.2.1.1⟩
  have goal : iii32OutcomeAtComparison.aimsToProduce (3 : Nat) (120 : Nat) true :=
    ⟨rfl,rfl,rfl,compositeEmbodied.persistence.III06 (3 : Nat) (taggedFinite 3 (by decide)),
      Sum.inl 8,compositeOperation120.presented⟩
  have removes := compositeEmbodied.III28PresentedRemove compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates
    iii32OutcomeAtComparison (iii32RemovalOutcome True) (3 : Nat) (0 : Nat) (4 : Nat)
    (108 : Nat) (51 : Nat) (120 : Nat) false true true rfl (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool))
    compositeOperation108.own (compositeBodyAt 108 (by decide) rfl) (compositeBodyAt 120 (by decide) rfl)
    compositeOperation108.bodily (fun no => no) compositeOperation120.bodily (fun no => no) old.2.1
    ⟨path.1,rfl,path.2.2.1.1⟩ source ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,trivial⟩
  exact ⟨earlier,goal,removes,fun ⟨_,_,_,_,_,no,_⟩ => no⟩


/-- Distinct strengths of two registered depictions and two aids
can be stipulated without identifying distinct felt responses.
Only the strict final transfer is inconsistent with this fixture. -/
theorem compositeIII34TwoOrderedAidsStillNeedStrictJoyTransfer :
    (compositePresentedReciprocal True).seeksOtherLove (3 : Nat) (108 : Nat) false ∧
    (∃ depictedLo depictedHi aidLo aidHi : Nat,
      depictedLo = 120 ∧ depictedHi = 124 ∧ depictedLo < depictedHi ∧
      aidLo = 50 ∧ aidHi = 53 ∧ aidLo < aidHi ∧
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (3 : Nat) (51 : Nat) false .joy) ∧
    ∀ greater : Nat → Nat → Prop, (∀ z, ¬ greater z z) →
      ¬ ∃ j k, compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (3 : Nat) j false .joy ∧
        compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
          (3 : Nat) k false .joy ∧ greater k j := by
  have bounds := compositeIII34ReciprocalAimDoesNotProvideStrictJoyPair
  obtain ⟨x,felt,_⟩ := compositeActualIII27EarlierNeutralityWithCurrentJoy.2.1
  have x51 := compositeOnlyJoyToken 3 x false felt
  subst x
  exact ⟨bounds.1,⟨120,124,50,53,rfl,rfl,by decide,rfl,rfl,by decide,felt⟩,bounds.2⟩

/-- Keeping the actual two-target presentation and the existing
love does not suffice for the rival-attribution bridge. Even if
the two depicted-bond premises are registered in a proposed
instance, its required sadness cue would contradict this
instance's independent attribution relation. -/
theorem compositeIII35RivalBondBridgeCannotBeAddedUnchanged :
    compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) (Sum.inl 8) true ∧
    compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) true ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution (3 : Nat) (108 : Nat) true .joy ∧
    ¬ ∃ J : EthicaClosed.ThroughIIIEmbodied.RivalBond compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution,
      J.previouslyExclusive (3 : Nat) (108 : Nat) true ∧
      J.depictsEqualOrCloserBond (3 : Nat) (108 : Nat) (120 : Nat) true := by
  have images := compositeIII35JointPresenceNoSecondHatred
  have love := compositeActualIII17SameObjectOpposedOrientations.1
  refine ⟨images.1,images.2.1,love,?_⟩
  rintro ⟨J,prior,depicted⟩
  obtain ⟨x,sad,_,cue⟩ := J.b35BondFrustrationWithAttribution
    (3 : Nat) (108 : Nat) (120 : Nat) true love prior depicted
  exact images.2.2.2
    ⟨x,sad,compositeAttribution.b15IdeaAccompanies (3 : Nat) (120 : Nat) x true cue⟩


def iii36cProtectedRecalledLoss (h e x : Nat) (t : Bool) : Prop :=
  e = 120 ∧ x = 52 ∧ t = true ∧ compositeExperienced h x t

def iii36cWithProtectedRecalledLoss :
    EthicaClosed.ThroughIIIEmbodied.PresentedFateLaws compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution compositePresentedPower compositePresentedEffort :=
  { compositePresentedFates with
    destroyedImage := fun stance h e x t =>
      match stance with
      | .protect => compositePresentedFates.destroyedImage .protect h e x t ∨ iii36cProtectedRecalledLoss h e x t
      | .exclude => compositePresentedFates.destroyedImage .exclude h e x t
    hindersEffort := fun h e x t =>
      compositePresentedFates.hindersEffort h e x t ∨ iii36cProtectedRecalledLoss h e x t
    b19DestructiveImageOpposesTendency := fun h e x t tends loss =>
      loss.elim (fun old => .inl (compositePresentedFates.b19DestructiveImageOpposesTendency h e x t tends old)) Or.inr
    b19ImpedimentClassifiesAsSadness := by
      intro h e x t routes
      rcases routes with old | added
      · exact compositePresentedFates.b19ImpedimentClassifiesAsSadness h e x t old
      · refine ⟨added.2.2.2,?_⟩
        change compositeContribution h x t = .sadness
        rw [added.2.1]
        rfl }

theorem compositeIII36cRememberedJoyAndGriefWithExplicitLoss :
    (∃ y, compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) y true .joy ∧ compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) y true ∧
      ¬ compositeAffectiveRecall.efficientSource (120 : Nat) y) ∧
    ¬ compositePresentedFates.destroyedImage .protect (3 : Nat) (120 : Nat) (52 : Nat) true ∧
    iii36cWithProtectedRecalledLoss.destroyedImage .protect (3 : Nat) (120 : Nat) (52 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness := by
  let episode : EthicaClosed.ThroughIIIEmbodied.PresentImageEpisode compositeEmbodied compositeAffectionLayer
      (3 : Nat) (4 : Nat) (120 : Nat) true :=
    ⟨true,compositeBodyAt 120 (by decide) rfl,compositeOperation120.bodily,fun z => z⟩
  have loss : iii36cWithProtectedRecalledLoss.destroyedImage .protect (3 : Nat) (120 : Nat) (52 : Nat) true :=
    .inr ⟨rfl,rfl,rfl,compositeActualIII19III20OneImageTwoResponseTokens.2.1.1⟩
  refine ⟨compositeActualIII36RecursWithPracticalAimNotRestoration.2.2.1,
    (fun old => (by decide : (120 : Nat) ≠ 108) old.1.1),loss,?_⟩
  exact compositeEmbodied.III36cPresented compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort iii36cWithProtectedRecalledLoss
    compositeAssociation (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) (108 : Nat) (52 : Nat) true
    rfl (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool)) compositeOperation120.own
    compositeOldCircumstance episode loss

/-- The competing registration with no strict increase can
already fail in the first link, before any effort comparison. -/
theorem compositeIII37NonStrictFirstLinkCannotBeCuredByStrictEffort :
    compositeAffectiveRecall.efficientSource (108 : Nat) (52 : Nat) ∧
    (1 : Nat) < 2 ∧
    (∀ a b : Nat, a < b → a+1 < b+1) ∧
    ¬ (compositeSaturatedEffort 1 + 1 < compositeSaturatedEffort 2 + 1) :=
  ⟨compositeIII37SameGriefAnchorEitherStrictOrSaturated.2.1,by decide,
    fun a b more => Nat.add_lt_add_right more 1,by decide⟩


/-- A strictly ranked second input can be hidden by the common
anchor when their combination is a maximum. Precisely crossing
that anchor is the extra condition for strict output order. -/
theorem compositeIII38MaximumStrictExactlyAboveSharedAnchor
    (anchor lo hi : Nat) (rank : lo < hi) :
    max anchor lo < max anchor hi ↔ anchor < hi := by
  constructor
  · intro greater
    by_cases reaches : anchor < hi
    · exact reaches
    · have bound : hi ≤ anchor := Nat.le_of_not_gt reaches
      rw [Nat.max_eq_left bound] at greater
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_max_left _ _)) greater)
  · intro reaches
    rw [Nat.max_eq_right (Nat.le_of_lt reaches)]
    exact Nat.max_lt.mpr ⟨reaches,rank⟩

theorem compositeIII38SameCauseHasExactMaximumThreshold :
    compositeAffectiveRecall.efficientSource (108 : Nat) (52 : Nat) ∧
    (max (2 : Nat) 0 = max 2 1) ∧
    (max (2 : Nat) 0 < max 2 3) ∧
    ∀ l h : Nat, l < h → (max (2 : Nat) l < max 2 h ↔ 2 < h) :=
  ⟨compositeIII38SameCauseAllowsDifferentCombinationLaws.1,rfl,by decide,
    fun l h rank => compositeIII38MaximumStrictExactlyAboveSharedAnchor 2 l h rank⟩

/-- Discounting self-credit does not leave merely the pictured
target. There is an independently registered third coordinate,
which is even the only credited source for this sadness token. -/
theorem compositeIII40ThirdSourceRemainsAfterSelfCreditIsExcluded :
    compositeImagination.presentsAsHere (3 : Nat) (120 : Nat) (Sum.inl 8) true ∧
    ¬ compositeEarlierSelfAssessment.seesSelfAsCause (3 : Nat) (106 : Nat) (52 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    compositeAffectiveRecall.efficientSource (108 : Nat) (52 : Nat) ∧
    (∀ e : Nat, compositeAffectiveRecall.attributesExternally (3 : Nat) e (52 : Nat) true ↔ e = 108) ∧
    (108 : Nat) ≠ 106 ∧ (108 : Nat) ≠ 120 := by
  have reported := compositeIII40CannotInferOtherAsRemainingCause
  have experienced := reported.2.1.1
  have source : compositeAffectiveRecall.efficientSource (108 : Nat) (52 : Nat) :=
    compositeIII37SameGriefAnchorEitherStrictOrSaturated.2.1
  refine ⟨compositeOperation120.presented,reported.1,reported.2.1,source,?_,by decide,by decide⟩
  intro e
  constructor
  · rintro (elicited | ⟨efficient,_⟩)
    · exact ((by decide : (52 : Nat) ≠ 51) elicited.2.1).elim
    · rcases efficient with asNeutral | asSad
      · exact ((by decide : (52 : Nat) ≠ 50) asNeutral.2).elim
      · exact asSad.1
  · intro same
    subst e
    exact .inr ⟨source,experienced⟩


theorem compositeIII42DisappointmentDoesNotAttributeGriefToRecipient :
    compositePresentedGratitude.gaveBenefit (3 : Nat) (120 : Nat) (106 : Nat) true .love ∧
    compositePresentedGratitude.expectsThanks (3 : Nat) (120 : Nat) (106 : Nat) (108 : Nat) true ∧
    compositePresentedGratitude.takesThisThanksAsMissing (3 : Nat) (120 : Nat) (106 : Nat) (108 : Nat) (52 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    compositeAffectiveRecall.attributesExternally (3 : Nat) (108 : Nat) (52 : Nat) true ∧
    ¬ compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) (52 : Nat) true := by
  have fromThird := compositeIII40ThirdSourceRemainsAfterSelfCreditIsExcluded.2.2.2.2.1
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
    compositeActualIII42ExpectedResponseNotRecipientOrGift.1,
    (fromThird 108).mpr rfl,fun received => (by decide : (120 : Nat) ≠ 108) ((fromThird 120).mp received)⟩

def iii43IncomingConflict (h e x : Nat) (t : Bool) : Prop :=
  h = 3 ∧ e = 108 ∧ x = 52 ∧ t = true

/-- The scope flag concerns just the shared contest of the efforts.
An incoming influence and its ending within an episode have distinct
predicates. Neither predicate denies the experienced sadness. -/
def iii43ReversalBySameConflict (shared : Prop) :
    EthicaClosed.ThroughIIIEmbodied.OppositionOfAffects compositeEmbodied Nat where
  effortsForSameConflict h e x t older later :=
    iii43IncomingConflict h e x t ∧ older = (1 : Nat) ∧ later = (2 : Nat) ∧ shared
  influencePersists := iii43IncomingConflict
  endsPriorInfluence h e x t := iii43IncomingConflict h e x t ∧ shared
  b43GreaterCounterEffortEndsPriorInfluence _ _ _ _ _ _ incoming aligned _ :=
    ⟨incoming,aligned.2.2.2⟩

theorem compositeIII43CountereffortEndsInfluenceOnlyInRegisteredConflict :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    (1 : Nat) < 2 ∧
    (iii43ReversalBySameConflict True).endsPriorInfluence (3 : Nat) (108 : Nat) (52 : Nat) true ∧
    (iii43ReversalBySameConflict False).influencePersists (3 : Nat) (108 : Nat) (52 : Nat) true ∧
    ¬ (iii43ReversalBySameConflict False).endsPriorInfluence (3 : Nat) (108 : Nat) (52 : Nat) true := by
  have incoming : iii43IncomingConflict (3 : Nat) (108 : Nat) (52 : Nat) true := ⟨rfl,rfl,rfl,rfl⟩
  have order : (1 : Nat) < 2 := by decide
  have done := compositeEmbodied.III43Suppressed (iii43ReversalBySameConflict True)
    (3 : Nat) (108 : Nat) (52 : Nat) true (fun (x : Nat) => x) (fun (x : Nat) => x)
    (fun _ _ le => le) (fun _ _ le => le) incoming ⟨incoming,rfl,rfl,trivial⟩ order
  exact ⟨compositeActualIII42ExpectedResponseNotRecipientOrGift.1,order,done,incoming,fun no => no.2⟩


/-- Only the dating of the sadness token changes. Both joy and
ordinary recall keep their original clauses and the same cues. -/
def iii44Experienced (retained : Prop) (h x : Nat) (t : Bool) : Prop :=
  (compositeExperienced h x t ∧ x ≠ 52) ∨ (h = 3 ∧ x = 52 ∧ (t = false ∨ retained))

theorem iii44CueIsNotSadness (e x : Nat) (cue : compositeCue e x) : x ≠ 52 := by
  rcases cue with left | right
  · rcases left.2 with eq | eq <;> omega
  · rcases right.2 with eq | eq <;> omega

theorem iii44ExperiencedAtCue (r : Prop) (h e x : Nat) (t : Bool) (cue : compositeCue e x) :
    iii44Experienced r h x t ↔ compositeExperienced h x t := by
  have no := iii44CueIsNotSadness e x cue
  exact ⟨fun hit => hit.elim And.left (fun wrong => (no wrong.2.1).elim),fun hit => .inl ⟨hit,no⟩⟩

def iii44Recall (retained : Prop) : EthicaPartIII.AffectiveRecall compositeImagination :=
  { compositeAffectiveRecall with
    experienced := iii44Experienced retained
    attributesExternally := fun h e y t => compositeElicited h e y t ∨
      (compositeEfficientAffectSource e y ∧ iii44Experienced retained h y t)
    b14RecallOfCueReinstatesAffect := by
      intro h b e d x y u t o p ordered left right cx cy oldX oldY currentX recall
      exact (iii44ExperiencedAtCue retained h d y t cy).mpr
        (compositeAffectiveRecall.b14RecallOfCueReinstatesAffect h b e d x y u t o p
        ordered left right cx cy
        ((iii44ExperiencedAtCue retained h e x u cx).mp oldX)
        ((iii44ExperiencedAtCue retained h d y u cy).mp oldY)
        ((iii44ExperiencedAtCue retained h e x t cx).mp currentX) recall) }

def iii44Attribution (retained : Prop) :
    EthicaClosed.ThroughIIIEmbodied.AffectAttribution compositeEmbodied compositeAffectionLayer
      (iii44Recall retained) where
  contribution := compositeContribution
  elicited := compositeElicited
  equalForce := compositeAttribution.equalForce
  b15Accidental := by
    intro h b e d x y u t o p left right cx cy recalls source neutral nowX nowY indirect
    exact compositeAttribution.b15Accidental h b e d x y u t o p left right
      cx cy recalls source neutral ((iii44ExperiencedAtCue retained h e x t cx).mp nowX)
      ((iii44ExperiencedAtCue retained h d y t cy).mp nowY) indirect
  b15IdeaAccompanies _ _ _ _ el := .inl el
  b16FeatureActivation := by
    intro h e z f y t el orig next image
    have kept := compositeAttribution.b16FeatureActivation h e z f y t el orig next image
    exact ⟨.inl ⟨kept.1,fun bad => (by decide : (52 : Nat) ≠ 51) (bad.symm.trans el.2.1)⟩,kept.2⟩
  b17DirectCauseAppearsAsSuch _ _ _ _ _ hit source := .inr ⟨source,hit⟩

theorem iii44ActualEarlierHatred (r : Prop) :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer (iii44Recall r) (iii44Attribution r)
      (3 : Nat) (108 : Nat) false .sadness := by
  have felt : iii44Experienced r 3 52 false := .inr ⟨rfl,rfl,.inl rfl⟩
  exact ⟨(52 : Nat),⟨felt,rfl⟩,.inr ⟨.inr ⟨rfl,rfl⟩,felt⟩⟩

theorem iii44ActualLaterJoy (r : Prop) :
    compositeEmbodied.Felt compositeAffectionLayer (iii44Recall r) (iii44Attribution r)
      (3 : Nat) (51 : Nat) true .joy ∧
    (iii44Recall r).attributesExternally (3 : Nat) (108 : Nat) (51 : Nat) true := by
  have joy := compositeActualIII21III23SocialDirectionInOneImage.1
  exact ⟨⟨.inl ⟨joy.1,by decide⟩,joy.2⟩,.inl ⟨.inr rfl,rfl,joy.1⟩⟩

theorem compositeIII44IIIIV46ReplacedStanceRequiresCessation :
    compositeEmbodied.AlignedRelief compositeAffectionLayer (iii44Recall False) (iii44Attribution False)
      (3 : Nat) (108 : Nat) false true ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer (iii44Recall True) (iii44Attribution True)
      (3 : Nat) (108 : Nat) false .sadness ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer (iii44Recall True) (iii44Attribution True)
      (3 : Nat) (108 : Nat) true .joy ∧
    ¬ compositeEmbodied.AlignedRelief compositeAffectionLayer (iii44Recall True) (iii44Attribution True)
      (3 : Nat) (108 : Nat) false true := by
  have ceased : ¬ compositeEmbodied.AffectiveOrientation compositeAffectionLayer
      (iii44Recall False) (iii44Attribution False) (3 : Nat) (108 : Nat) true .sadness := by
    rintro ⟨x,felt,_⟩
    rcases felt.1 with original | adjusted
    · exact original.2 (compositeOnlySadnessToken 3 x true ⟨original.1,felt.2⟩)
    · exact adjusted.2.2.elim Bool.noConfusion id
  have joy := iii44ActualLaterJoy False
  have keptJoy := iii44ActualLaterJoy True
  have persisted : compositeEmbodied.AffectiveOrientation compositeAffectionLayer
      (iii44Recall True) (iii44Attribution True) (3 : Nat) (108 : Nat) true .sadness := by
    have hit : iii44Experienced True 3 52 true := .inr ⟨rfl,rfl,.inr trivial⟩
    exact ⟨(52 : Nat),⟨hit,rfl⟩,.inr ⟨.inr ⟨rfl,rfl⟩,hit⟩⟩
  exact ⟨compositeEmbodied.IV46LaterJoyAfterCessation compositeAffectionLayer
      (iii44Recall False) (iii44Attribution False) (108 : Nat) (3 : Nat) (51 : Nat) false true
      (.inl rfl) (fun no => Bool.noConfusion no) (iii44ActualEarlierHatred False) ceased joy.1 joy.2,
    iii44ActualEarlierHatred True,⟨(51 : Nat),keptJoy.1,keptJoy.2⟩,fun relief => relief.2.2.2.1 persisted⟩


def iii45AttributedRival (enabled : Prop) (h z x : Nat) (t : Bool) : Prop :=
  h = 3 ∧ z = 120 ∧ x = 52 ∧ t = true ∧ enabled

def iii45Recall (enabled : Prop) : EthicaPartIII.AffectiveRecall compositeImagination :=
  { compositeAffectiveRecall with attributesExternally := fun h z x t =>
      compositeAffectiveRecall.attributesExternally h z x t ∨ iii45AttributedRival enabled h z x t }

def iii45Attribution (enabled : Prop) :
    EthicaClosed.ThroughIIIEmbodied.AffectAttribution compositeEmbodied compositeAffectionLayer
      (iii45Recall enabled) where
  contribution := compositeContribution
  elicited := compositeElicited
  equalForce := compositeAttribution.equalForce
  b15Accidental := compositeAttribution.b15Accidental
  b15IdeaAccompanies h e y t el := .inl (compositeAttribution.b15IdeaAccompanies h e y t el)
  b16FeatureActivation := compositeAttribution.b16FeatureActivation
  b17DirectCauseAppearsAsSuch h z y t img seen cause :=
    .inl (compositeAttribution.b17DirectCauseAppearsAsSuch h z y t img seen cause)

def iii45Fates (enabled : Prop) :
    EthicaClosed.ThroughIIIEmbodied.PresentedFateLaws compositeEmbodied compositeAffectionLayer
      (iii45Recall enabled) (iii45Attribution enabled) compositePresentedPower compositePresentedEffort where
  preservedImage := compositePresentedFates.preservedImage
  destroyedImage := compositePresentedFates.destroyedImage
  aidsEffort := compositePresentedFates.aidsEffort
  hindersEffort := compositePresentedFates.hindersEffort
  b19LovedImageSupportsThinking := by
    intro h e i t _ here _
    obtain ⟨_,_,own,_,_,_,_,_⟩ := here
    exact own.1
  b19PreservingImageSupportsTendency := compositePresentedFates.b19PreservingImageSupportsTendency
  b19DestructiveImageOpposesTendency := compositePresentedFates.b19DestructiveImageOpposesTendency
  b20HatedImageRestrictsThinking := by
    intro h e i t _ here _
    obtain ⟨_,_,own,_,_,rep,_,_⟩ := here
    exact ⟨rep.1,own.1⟩
  b20DestructiveImageSupportsExclusion := compositePresentedFates.b20DestructiveImageSupportsExclusion
  b19AidClassifiesAsJoy := compositePresentedFates.b19AidClassifiesAsJoy
  b19ImpedimentClassifiesAsSadness := compositePresentedFates.b19ImpedimentClassifiesAsSadness

def iii45ObservedPerspective (enabled : Prop) :
    EthicaClosed.ThroughIIIEmbodied.PresentedSocialImageTransfer compositeEmbodied compositeAffectionLayer
      (iii45Recall enabled) (iii45Attribution enabled) compositePresentedPower compositePresentedEffort
      (iii45Fates enabled) where
  depictsJoy := compositeSocialPresentation.depictsJoy
  depictsSadness := compositeSocialPresentation.depictsSadness
  depictsThroughCause h e x z t :=
    compositeSocialPresentation.depictsThroughCause h e x z t ∨
      (e = (108 : Nat) ∧ iii45AttributedRival enabled h z x t)
  b21JoyOfOtherFiguresAsPreservation := compositeSocialPresentation.b21JoyOfOtherFiguresAsPreservation
  b21SadnessOfOtherFiguresAsDestruction := compositeSocialPresentation.b21SadnessOfOtherFiguresAsDestruction
  b22CauseAppearsWithOwnAffect h e x z t k cause felt :=
    cause.elim (fun original => .inl (compositeSocialPresentation.b22CauseAppearsWithOwnAffect h e x z t k original felt))
      (fun paired => .inr paired.2)

theorem compositeIII45DepictedRivalTransfersSadnessWithoutEfficientCause :
    (iii45ObservedPerspective False).depictsSadness .protect (3 : Nat) (108 : Nat) (52 : Nat) true ∧
    (iii45ObservedPerspective True).depictsSadness .protect (3 : Nat) (108 : Nat) (52 : Nat) true ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer (iii45Recall True) (iii45Attribution True)
      (3 : Nat) (120 : Nat) true .sadness ∧
    ¬ compositeEmbodied.AffectiveOrientation compositeAffectionLayer (iii45Recall False) (iii45Attribution False)
      (3 : Nat) (120 : Nat) true .sadness ∧
    ¬ (iii45Recall True).efficientSource (120 : Nat) (52 : Nat) := by
  have picture := compositeIII45CopiedSadnessDoesNotIdentifyRival.1
  let episode : EthicaClosed.ThroughIIIEmbodied.PresentImageEpisode compositeEmbodied compositeAffectionLayer
      (3 : Nat) (4 : Nat) (108 : Nat) true :=
    ⟨false,compositeBodyAt 108 (by decide) rfl,compositeOperation108.bodily,fun bad => bad⟩
  obtain ⟨x,joy,linked⟩ := compositeActualIII17SameObjectOpposedOrientations.1
  have love : compositeEmbodied.AffectiveOrientation compositeAffectionLayer (iii45Recall True) (iii45Attribution True)
      (3 : Nat) (108 : Nat) true .joy := ⟨x,joy,.inl linked⟩
  have positive := compositeEmbodied.III45Presented compositeAffectionLayer (iii45Recall True) (iii45Attribution True)
    compositePresentedPower compositePresentedEffort (iii45Fates True) (iii45ObservedPerspective True)
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (120 : Nat) (52 : Nat) true
    rfl (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool)) compositeOperation108.own episode
    love picture (.inr ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  refine ⟨picture,picture,positive,?_,?_⟩
  · rintro ⟨y,felt,original | added⟩
    · exact compositeIII35JointPresenceNoSecondHatred.2.2.2 ⟨y,felt,original⟩
    · exact added.2.2.2.2
  · rintro (earlier | later)
    · exact (by decide : (52 : Nat) ≠ 50) earlier.2
    · exact (by decide : (120 : Nat) ≠ 108) later.1


/-- Add a third member to the shown label, without adding a
presentation of that member or changing the causal vocabulary. -/
def iii46ExtendedCue (e x : Nat) : Prop :=
  compositeCue e x ∨ (e = 116 ∧ x = 53)

theorem iii46OnlyOriginalCueCanBeExperienced (h e x : Nat) (t : Bool)
    (cue : iii46ExtendedCue e x) (experienced : compositeExperienced h x t) : compositeCue e x := by
  rcases cue with old | added
  · exact old
  · rcases experienced.2 with x50 | (joy | sad)
    · omega
    · have x51 := joy.1
      omega
    · have x52 := sad.1
      omega

theorem iii46AddedMemberNotPresented (h : Nat) (t : Bool) :
    ¬ ImaginesAt compositeParts compositeImagination h (116 : Nat) t := by
  rintro ⟨_,_,⟨b,o,_,joint,_,_,_,_⟩⟩
  rcases joint.2 with first | second
  · exact (by decide : (116 : Nat) ≠ 108) first.1
  · exact (by decide : (116 : Nat) ≠ 120) second.1

def iii46RecallWithThirdMember : EthicaPartIII.AffectiveRecall compositeImagination :=
  { compositeAffectiveRecall with
    cue := iii46ExtendedCue
    b14RecallOfCueReinstatesAffect := by
      intro h b e d x y u t o p order first second cx cy oldX oldY nowX recalled
      exact compositeAffectiveRecall.b14RecallOfCueReinstatesAffect h b e d x y u t o p
        order first second (iii46OnlyOriginalCueCanBeExperienced h e x u cx oldX)
        (iii46OnlyOriginalCueCanBeExperienced h d y u cy oldY) oldX oldY nowX recalled }

def iii46AttributionWithThirdMember :
    EthicaClosed.ThroughIIIEmbodied.AffectAttribution compositeEmbodied compositeAffectionLayer
      iii46RecallWithThirdMember where
  contribution := compositeContribution
  elicited := compositeElicited
  equalForce := compositeAttribution.equalForce
  b15Accidental := by
    intro h b e d x y u t o p first second cx cy recalled source neutral nowX nowY indirect
    exact compositeAttribution.b15Accidental h b e d x y u t o p first second
      (iii46OnlyOriginalCueCanBeExperienced h e x t cx nowX)
      (iii46OnlyOriginalCueCanBeExperienced h d y t cy nowY) recalled source neutral nowX nowY indirect
  b15IdeaAccompanies := compositeAttribution.b15IdeaAccompanies
  b16FeatureActivation := by
    intro h e z f y t activated origin target image
    rcases target with old | newMember
    · exact ⟨activated.2.2,⟨old.elim (fun p => .inl p.1) (fun p => .inr p.1),activated.2⟩⟩
    · have third : z = (116 : Nat) := newMember.1
      subst z
      exact (iii46AddedMemberNotPresented h t image).elim
  b17DirectCauseAppearsAsSuch := compositeAttribution.b17DirectCauseAppearsAsSuch

def iii46GroupWithThirdMember :
    EthicaClosed.ThroughIIIEmbodied.UniversalLabeling compositeEmbodied compositeAffectionLayer
      iii46RecallWithThirdMember where
  representedAsMember e f := compositeGroupCue.representedAsMember e f ∨ (e = (116 : Nat) ∧ f = (53 : Nat))
  b46LabelIsCue _ _ p := p.elim (fun old => .inl (compositeGroupCue.b46LabelIsCue _ _ old)) Or.inr

theorem compositeIII46MembershipWithoutAnImageDoesNotExtendOrientation :
    iii46GroupWithThirdMember.representedAsMember (116 : Nat) (53 : Nat) ∧
    iii46GroupWithThirdMember.representedAsMember (108 : Nat) (53 : Nat) ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer iii46RecallWithThirdMember iii46AttributionWithThirdMember
      (3 : Nat) (108 : Nat) true .joy ∧
    ¬ compositeEmbodied.AffectiveOrientation compositeAffectionLayer iii46RecallWithThirdMember iii46AttributionWithThirdMember
      (3 : Nat) (116 : Nat) true .joy := by
  have label108 : iii46GroupWithThirdMember.representedAsMember (108 : Nat) (53 : Nat) :=
    .inl ⟨rfl,.inr rfl⟩
  have label120 : iii46GroupWithThirdMember.representedAsMember (120 : Nat) (53 : Nat) :=
    .inl ⟨rfl,.inl rfl⟩
  have original := compositeActualIII46LabelTransfersAttributionNotCause
  have transfer := compositeEmbodied.III46 compositeAffectionLayer iii46RecallWithThirdMember
    iii46AttributionWithThirdMember iii46GroupWithThirdMember
    (3 : Nat) (120 : Nat) (53 : Nat) (51 : Nat) true .joy label120
    compositeActualIII21III23SocialDirectionInOneImage.1 compositeActualIII14III15RecalledJoy.2.1 original.2.2
  refine ⟨.inr ⟨rfl,rfl⟩,label108,transfer.2 (108 : Nat) label108 compositeActualRecalled108IsAnImage,?_⟩
  rintro ⟨y,_,attributed⟩
  rcases attributed with linked | ⟨efficient,_⟩
  · rcases linked.1 with a | b <;> omega
  · rcases efficient with a | b
    · exact (by decide : (116 : Nat) ≠ 120) a.1
    · exact (by decide : (116 : Nat) ≠ 108) b.1


def iii47LaterAssociationRecall : EthicaPartIII.AffectiveRecall compositeImagination :=
  { iii44Recall True with attributesExternally := fun h z x t =>
      (compositeElicited h z x t ∧ t = true) ∨
      (compositeEfficientAffectSource z x ∧ iii44Experienced True h x t) }

def iii47LaterAssociation :
    EthicaClosed.ThroughIIIEmbodied.AffectAttribution compositeEmbodied compositeAffectionLayer
      iii47LaterAssociationRecall where
  contribution := compositeContribution
  elicited h z x t := compositeElicited h z x t ∧ t = true
  equalForce := compositeAttribution.equalForce
  b15Accidental := by
    intro h b e d x y u t o p first second cueX cueY recalled efficient neutral nowX nowY different
    exact ⟨(iii44Attribution True).b15Accidental h b e d x y u t o p first second cueX cueY
      recalled efficient neutral nowX nowY different,recalled.2.1⟩
  b15IdeaAccompanies _ _ _ _ el := .inl el
  b16FeatureActivation := by
    intro h e z f y t el cue1 cue2 image
    have new := (iii44Attribution True).b16FeatureActivation h e z f y t el.1 cue1 cue2 image
    exact ⟨new.1,new.2,el.2⟩
  b17DirectCauseAppearsAsSuch _ _ _ _ _ seen source := .inr ⟨source,seen⟩

def iii47Imitation :
    EthicaClosed.ThroughIIIEmbodied.EarlierScopedImitation compositeEmbodied compositeAffectionLayer
      iii47LaterAssociationRecall iii47LaterAssociation where
  similarInThisOperation (b e : Nat) (o : Bool) :=
    b = 4 ∧ e = 120 ∧ o = true ∧ compositeMotion.jointlyDeterminesEffect b e o
  depictsAffect (h : Nat) i (e y : Nat) (t : Bool) k :=
    h = 3 ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ e = 120 ∧ y = 110 ∧ t = true ∧
    k = EthicaClosed.ThroughIIIEmbodied.ImitatedKind.sadness
  responseOfSameKind (b : Nat) (o : Bool) i (x : Nat) k :=
    b = 4 ∧ o = true ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ x = 52 ∧
    k = EthicaClosed.ThroughIIIEmbodied.ImitatedKind.sadness
  similarOperationProvidesResponse _ _ _ _ _ _ _ _ similar rep _ _ depicted :=
    ⟨(52 : Nat),similar.1,similar.2.2.1,rep.1,rfl,depicted.2.2.2.2.2⟩
  neutralObserverFeelsSameKind := by
    intro h b e o i x t k own _ _ _ mapped
    have hx := mapped.2.2.2.1
    have tone := mapped.2.2.2.2
    subst x; subst k
    exact ⟨.inr ⟨own.1,rfl,.inr trivial⟩,rfl⟩
  depictsCause _ _ _ _ _ := False
  attributedCauseInSameImage _ _ _ _ _ _ _ _ _ _ _ impossible := impossible.elim

theorem iii47EarlierNeutralityForTarget120 :
    compositeEmbodied.NoEarlierLoveOrHate compositeAffectionLayer iii47LaterAssociationRecall
      iii47LaterAssociation (3 : Nat) (120 : Nat) true := by
  intro s _ before
  cases s
  · constructor
    · rintro ⟨x,felt,associated | direct⟩
      · exact Bool.noConfusion associated.2
      · rcases direct.1 with first | other
        · have atNeutral := first.2
          subst x
          exact EthicaClosed.ThroughIIIEmbodied.Direction.noConfusion felt.2
        · exact (by decide : (120 : Nat) ≠ 108) other.1
    · rintro ⟨x,felt,associated | direct⟩
      · exact Bool.noConfusion associated.2
      · rcases direct.1 with first | other
        · have atNeutral := first.2
          subst x
          exact EthicaClosed.ThroughIIIEmbodied.Direction.noConfusion felt.2
        · exact (by decide : (120 : Nat) ≠ 108) other.1
  · exact (before rfl).elim

theorem compositeIII47EarlierNeutralityGivesDistinctImitatedGrief :
    compositeEmbodied.NoEarlierLoveOrHate compositeAffectionLayer iii47LaterAssociationRecall
      iii47LaterAssociation (3 : Nat) (120 : Nat) true ∧
    ∃ z, (51 : Nat) ≠ z ∧
      compositeEmbodied.Felt compositeAffectionLayer iii47LaterAssociationRecall iii47LaterAssociation
        (3 : Nat) (51 : Nat) true .joy ∧
      compositeEmbodied.Felt compositeAffectionLayer iii47LaterAssociationRecall iii47LaterAssociation
        (3 : Nat) z true .sadness := by
  have joy := (iii44ActualLaterJoy True).1
  exact ⟨iii47EarlierNeutralityForTarget120,
    compositeEmbodied.III47AtEarlierNeutrality compositeAffectionLayer iii47LaterAssociationRecall
      iii47LaterAssociation iii47Imitation (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) (110 : Nat)
      (51 : Nat) true true rfl trivial (mixedGodAt (O := Bool))
      compositeOperation120.own (compositeBodyAt 120 (by decide) rfl)
      compositeOperation120.bodily (fun no => no) ⟨rfl,rfl,rfl,compositeOperation120.bodily.1⟩
      iii47EarlierNeutralityForTarget120 (fun _ rep _ => ⟨rfl,rep.1,rfl,rfl,rfl,rfl⟩) joy⟩


/-- The detachment changes just one target of the same sadness;
the survivor is not another response or a new efficient cause. -/
theorem compositeIII48DetachmentKeepsSadnessAndOtherAttribution :
    compositeEmbodied.DirectedThroughResponse compositeAffectionLayer (iii45Recall True) (iii45Attribution True)
      (3 : Nat) (120 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositeEmbodied.DirectedThroughResponse compositeAffectionLayer (iii45Recall False) (iii45Attribution False)
      (3 : Nat) (120 : Nat) (52 : Nat) true .sadness ∧
    compositeEmbodied.DirectedThroughResponse compositeAffectionLayer (iii45Recall False) (iii45Attribution False)
      (3 : Nat) (108 : Nat) (52 : Nat) true .sadness := by
  have felt := compositeActualIII21III23SocialDirectionInOneImage.2.1
  have recorded := compositeIII40ThirdSourceRemainsAfterSelfCreditIsExcluded.2.2.2.2.1
  have lost : ¬ (iii45Recall False).attributesExternally (3 : Nat) (120 : Nat) (52 : Nat) true := by
    rintro (old | on)
    · exact (by decide : (120 : Nat) ≠ 108) ((recorded 120).mp old)
    · exact on.2.2.2.2
  exact ⟨⟨felt,.inr ⟨rfl,rfl,rfl,rfl,trivial⟩⟩,
    compositeEmbodied.III48 compositeAffectionLayer (iii45Recall False) (iii45Attribution False)
      (3 : Nat) (120 : Nat) (52 : Nat) true .sadness lost,
    ⟨felt,.inl ((recorded 108).mpr rfl)⟩⟩

def iii50DoubtAndInstability (instability : Prop) :
    EthicaClosed.ThroughIIIEmbodied.DatedDoubt compositeEmbodied compositeAffectionLayer
      compositeTemporalComparisonCore where
  doubtfulOutcome (h : Nat) i (t : Bool) := h = 3 ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ t = true
  unstable (h y : Nat) (t : Bool) := h = 3 ∧ y = 51 ∧ t = true ∧ instability

theorem compositeIII50DatedDoubtIsNotInstability :
    compositeEmbodied.IsHopeOrFear compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      compositeTemporalComparisonCore (iii50DoubtAndInstability True)
      (3 : Nat) (51 : Nat) (Sum.inl 8) true .future .joy ∧
    (iii50DoubtAndInstability False).doubtfulOutcome (3 : Nat) (Sum.inl 8) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    ¬ compositeEmbodied.IsHopeOrFear compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      compositeTemporalComparisonCore (iii50DoubtAndInstability False)
      (3 : Nat) (51 : Nat) (Sum.inl 8) true .future .joy := by
  have fromRecall := compositeEmbodied.III50FromRecurrence compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositeAssociation compositeTemporalComparisonCore (iii50DoubtAndInstability True)
    (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) (108 : Nat) (Sum.inl 8) true .future .joy
    rfl trivial (mixedGodAt (O := Bool)) compositeOperation120.own compositeOldCircumstance
    rfl (.inl rfl) (fun eq => EthicaPartIII.TimeReference.noConfusion eq)
    trivial ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,trivial⟩ rfl
  refine ⟨fromRecall.1,⟨rfl,rfl,rfl⟩,fromRecall.1.2.1,?_⟩
  intro bad
  exact bad.2.2.2.2.2.2.2.2


def iii52AttentionSwitch (h e d : Nat) (t : Bool) : Prop :=
  d ≠ e ∧ compositeImagination.remembersAt h d t

def iii52SelectedFeature (h z : Nat) (t : Bool) : Prop :=
  h = 3 ∧ z = 108 ∧ t = true

def iii52ShorteningComparison :
    EthicaClosed.ThroughIIIEmbodied.AttentionComparison compositeEmbodied compositeAffectionLayer Nat where
  span _ (z : Nat) _ := if z = 108 then 2 else 1
  imaginesUniqueFeature := iii52SelectedFeature
  switchesFrom := iii52AttentionSwitch
  b52RecallCanDisplaceAttention _ _ _ _ different recall := ⟨different,recall⟩
  b52SwitchShortensComparedWithSingularImage := by
    intro h e d z t changed focused
    have old : d = (108 : Nat) := changed.2.1
    have targetEq : z = (108 : Nat) := focused.2.1
    have other : e ≠ (108 : Nat) := fun eq => changed.1 (old.trans eq.symm)
    simp [targetEq,other]

/-- Actual associative recall under II.18 supplies the switch
record, but does not fix its duration comparison. In particular an
equal-span interpretation cannot validate the last III.52 field
for these very two records, although the records are unchanged. -/
theorem compositeIII52SwitchRecordStillNeedsShorteningRule :
    compositeImagination.remembersAt (3 : Nat) (108 : Nat) true ∧
    iii52AttentionSwitch (3 : Nat) (120 : Nat) (108 : Nat) true ∧
    iii52SelectedFeature (3 : Nat) (108 : Nat) true ∧
    iii52ShorteningComparison.span (3 : Nat) (120 : Nat) true <
      iii52ShorteningComparison.span (3 : Nat) (108 : Nat) true ∧
    ¬ (∀ h e d z : Nat, ∀ t : Bool, iii52AttentionSwitch h e d t → iii52SelectedFeature h z t →
      (fun (_ _ : Nat) (_ : Bool) => 1) h e t < (fun (_ _ : Nat) (_ : Bool) => 1) h z t) := by
  have learned : LearnedTogether compositeParts compositeImagination (4 : Nat) (120 : Nat) (108 : Nat) :=
    ⟨false,true,false,⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩,
      ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,.inr (.inl rfl),.inl rfl⟩⟩
  have distinct : (108 : Nat) ≠ 120 := by decide
  have focus : iii52SelectedFeature (3 : Nat) (108 : Nat) true := ⟨rfl,rfl,rfl⟩
  have actual := compositeEmbodied.III52 compositeAffectionLayer iii52ShorteningComparison compositeAssociation
    (3 : Nat) (0 : Nat) (4 : Nat) (120 : Nat) (108 : Nat) (108 : Nat) true
    rfl trivial (mixedGodAt (O := Bool)) compositeOperation120.own ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    (compositeBodyAt 108 (by decide) rfl) distinct learned (fun no => no) focus
  have changed : iii52AttentionSwitch (3 : Nat) (120 : Nat) (108 : Nat) true := ⟨distinct,actual.1⟩
  exact ⟨actual.1,changed,focus,actual.2,fun impossible =>
    (Nat.lt_irrefl 1) (impossible 3 120 108 108 true changed focus)⟩


def iii55ImpotenceImage (h y : Nat) (t : Bool) : Prop := h = (3 : Nat) ∧ y = (52 : Nat) ∧ t = true

/-- The known self and an actual act by that self are compatible with
recording an image of incapacity and an already present grief.  Which
effort, if any, is blocked is a separate relation. -/
def iii55RecordedEffort (registered : Bool) :
    ThroughIIIEmbodied.SelectiveEffort compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution where
  triesQuaOwnNature h x t := h = (3 : Nat) ∧ x = (106 : Nat) ∧ t = true
  affirmsOwnPower h x t := h = (3 : Nat) ∧ x = (106 : Nat) ∧ t = true
  imagesImpotence h y t := iii55ImpotenceImage h y t ∧ registered = true
  blocksOwnEffort h x y t := h = (3 : Nat) ∧ x = (106 : Nat) ∧ y = (52 : Nat) ∧ t = true ∧ registered = true
  b54ProfileAffirmsOwnPower := fun _ _ _ _ same => same
  b55ImpotenceOccursAsThwartedEffort := by
    rintro h y t ⟨⟨hh,hy,ht⟩,on⟩
    exact ⟨(106 : Nat), ⟨hh,rfl,ht⟩,hh,rfl,hy,ht,on⟩
  b55ThwartingOfAffirmativeEffortIsSadness := by
    rintro h x y t _ ⟨rfl,_,rfl,rfl,_⟩
    exact compositeActualIII42ExpectedResponseNotRecipientOrGift.1

theorem compositeIII55RecordedBlockCanBeUsedThroughIII54 :
    (iii55RecordedEffort true).affirmsOwnPower (3 : Nat) (106 : Nat) true ∧
    ∃ x, (iii55RecordedEffort true).triesQuaOwnNature (3 : Nat) x true ∧
      (iii55RecordedEffort true).affirmsOwnPower (3 : Nat) x true ∧
      (iii55RecordedEffort true).blocksOwnEffort (3 : Nat) x (52 : Nat) true ∧
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (3 : Nat) (52 : Nat) true .sadness := by
  have finite : compositeEmbodied.M.FiniteDeterminate (3 : Nat) := taggedFinite (3 : Nat) (by decide)
  exact ⟨compositeEmbodied.III54 compositeAffectionLayer compositeAffectiveRecall compositeAttribution
    (iii55RecordedEffort true) (3 : Nat) (106 : Nat) true finite ⟨rfl,rfl,rfl⟩,
    compositeEmbodied.III55 compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (iii55RecordedEffort true) (3 : Nat) (52 : Nat) true finite ⟨⟨rfl,rfl,rfl⟩,rfl⟩⟩

theorem compositeIII55KeepOwnEffortAndSadnessWithoutBlock :
    compositeSelfKnowledge.knowsSelf (3 : Nat) ∧
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    (iii55RecordedEffort false).affirmsOwnPower (3 : Nat) (106 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ ∃ x, (iii55RecordedEffort false).triesQuaOwnNature (3 : Nat) x true ∧
      (iii55RecordedEffort false).blocksOwnEffort (3 : Nat) x (52 : Nat) true := by
  have finite : compositeEmbodied.M.FiniteDeterminate (3 : Nat) := taggedFinite (3 : Nat) (by decide)
  refine ⟨compositeActualII23MediatedSelf.1,compositeActualIII01III03ScopedOrigins.1,
    compositeEmbodied.III54 compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (iii55RecordedEffort false) (3 : Nat) (106 : Nat) true finite ⟨rfl,rfl,rfl⟩,
    compositeActualIII42ExpectedResponseNotRecipientOrGift.1,?_⟩
  rintro ⟨x,_,_,_,_,_,bad⟩
  exact Bool.noConfusion bad

/-- Keeping the raw image as in the positive reconstruction,
but the unblocked effort relation of the negative comparison, precludes
a block witness. This is the first bridge, not the sadness conclusion. -/
theorem compositeIII55ImageNotEnoughForSpecificBlockedEffort :
    iii55ImpotenceImage (3 : Nat) (52 : Nat) true ∧
    ¬ ∃ x, (iii55RecordedEffort false).triesQuaOwnNature (3 : Nat) x true ∧
      (iii55RecordedEffort false).blocksOwnEffort (3 : Nat) x (52 : Nat) true :=
  ⟨⟨rfl,rfl,rfl⟩,compositeIII55KeepOwnEffortAndSadnessWithoutBlock.2.2.2.2⟩


/-- The exact II.16 joint-episode fiber is shared by two external
contributors; a reading that factors through just this perceived idea
cannot recover any descriptor which distinguishes those contributors. -/
theorem compositeIII56NoKindRecoveryFromUnmarkedPercept {K : Type}
    (kind : Nat → K) (decode : IdeaCoordinate → K)
    (distinct : kind 108 ≠ kind 120) :
    ¬ ∀ e : Nat,
      compositeC.CorrelatesObservedEpisode compositeAffectionLayer (3 : Nat) (Sum.inl 8) (4 : Nat) e →
      decode (Sum.inl 8) = kind e := by
  intro reflects
  have left := (compositeII16c2ExactJointEpisodeFiberForIdea8 4 108).mpr ⟨rfl,Or.inl rfl⟩
  have right := (compositeII16c2ExactJointEpisodeFiberForIdea8 4 120).mpr ⟨rfl,Or.inr rfl⟩
  exact distinct ((reflects 108 left).symm.trans (reflects 120 right))

/-- Even an arbitrary classification of the idea coordinate cannot
supply the left inverse used in the existing III.56 reconstruction
if one chooses to distinguish these two contributor kinds. -/
theorem compositeIII56SourceRetainingCorrespondenceCannotFactorThroughSharedIdea
    {R : Type}
    (B : ThroughIIIEmbodied.SpeciesCorrespondence (Fin 2) R)
    (receive : IdeaCoordinate → R) :
    ¬ ∀ a : Fin 2,
      compositeC.CorrelatesObservedEpisode compositeAffectionLayer (3 : Nat) (Sum.inl 8)
        (4 : Nat) (actualTwoContributors a) →
      B.induced a = receive (Sum.inl 8) := by
  intro through
  have c0 : compositeC.CorrelatesObservedEpisode compositeAffectionLayer (3 : Nat) (Sum.inl 8)
      (4 : Nat) (actualTwoContributors 0) :=
    (compositeII16c2ExactJointEpisodeFiberForIdea8 _ _).mpr ⟨rfl,Or.inl rfl⟩
  have c1 : compositeC.CorrelatesObservedEpisode compositeAffectionLayer (3 : Nat) (Sum.inl 8)
      (4 : Nat) (actualTwoContributors 1) :=
    (compositeII16c2ExactJointEpisodeFiberForIdea8 _ _).mpr ⟨rfl,Or.inr rfl⟩
  have collision := (through 0 c0).trans (through 1 c1).symm
  exact (by decide : (0 : Fin 2) ≠ 1) ((ThroughIIIEmbodied.III56 B).1 0 1 collision)

/-- The candidate's finite own-nature effects of this subject can
only use the old successor, the recorded act, or the new same-sector
successor. This is an upper bound on targets, not an assertion that
every listed effect is active. -/
theorem compositeFromSelf3EffectTargets (y : Nat)
    (produced : featureConceptualEdgeBase.EffectFollowsFromNature (3 : Nat) y) :
    y = 4 ∨ y = 106 ∨ y = 7 := by
  change (((3 : Nat) = 0 ∧ y ≠ 0) ∨ scopedFiniteNature 3 y) at produced
  rcases produced with ⟨bad,_⟩ | ⟨_,((⟨_,old⟩ | ⟨_,active⟩) | ⟨_,next⟩)⟩
  · omega
  · exact .inl old
  · exact .inr (.inl active)
  · exact .inr (.inr (next.trans (show occurrenceNext 3 = 7 from rfl)))


/-- The local claim excluding active sadness is true in the very
model which does not classify the recorded sadness as a passion. -/
theorem compositeIII59ExcludesActiveSadnessWithoutPassiveBridge :
    (∀ h x t k,
      compositeEmbodied.ImitatedFeeling compositeAffectionLayer compositeAffectiveRecall compositeAttribution h x t k →
      compositeAffect.Acts h x → k = .joy ∨ k = .desire) ∧
    ¬ ThroughIIIEmbodied.SadnessInScope compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution := by
  have earlier := compositeV33V34EternalLoveAndDatedSadnessNotSameClassification
  refine ⟨(compositeEmbodied.III59IffExcludesActiveSadness
    compositeAffectionLayer compositeAffectiveRecall compositeAttribution).2 ?_,?_⟩
  · intro h x t sad active
    have who : h = (3 : Nat) := sad.1.1
    have tok := compositeOnlySadnessToken h x t sad
    subst h; subst x
    rcases compositeFromSelf3EffectTargets 52 active.1 with e | e | e <;> omega
  · intro bridge
    exact earlier.2.2.2.1
      (bridge.b59ThisSadnessIsPassive (3 : Nat) (52 : Nat) true earlier.2.2.1)

/-- Neither the actual duration of this body nor the successful
III.59 conclusion makes the observed sadness a registered passion
for V.34. No change is made to the adequate eternal idea. -/
theorem compositeIII59ConclusionDoesNotSupplyV34PassionAtThisSadness :
    compositeLoveVocabulary.eternalLoveAspect (Sum.inr 6) ∧
    compositeTemporalMind.bodyEnduresAt (4 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) (52 : Nat) true .sadness ∧
    ∀ S : ThroughVEternalKnowledge.TemporalPassionScope compositeEternalKnowledge,
      ¬ S.occursAsPassion (3 : Nat) (52 : Nat) true := by
  have prior := compositeV33V34EternalLoveAndDatedSadnessNotSameClassification
  refine ⟨prior.1,prior.2.1,prior.2.2.1,?_⟩
  intro S classified
  have consequence := compositeEternalKnowledge.V34 S (3 : Nat) (4 : Nat) (52 : Nat) true ⟨rfl,rfl⟩ classified
  exact prior.2.2.2.1 consequence.1

/-- Keep the very same reflected adequate idea, the act realized
through it, and the subject's persistence. The experienced joy
and the ordinary desire still do not belong to an active effect
at the selected time. -/
theorem compositeIII58ActualAdequateReflectionStillNeedsAffectLink :
    (∃ j, featureConceptualEdgeBase.ideatum j =
      .existence (featureConceptualEdgeEpisode.ideaMode (Sum.inr 6)) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) j ∧
      featureConceptualEdgeEpisode.AdequateIdea j) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 6) (106 : Nat) ∧
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    compositeConatus.tendsToPersist (3 : Nat) ∧
    (¬ ∃ x, compositeAffect.Acts (3 : Nat) x ∧
      compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution (3 : Nat) x true .joy) ∧
    (¬ ∃ z, compositeAffect.Acts (3 : Nat) z ∧
      compositeAffectiveRecall.Desire (3 : Nat) z true) := by
  obtain ⟨i,tag,_,_,seen,adequate,_⟩ := compositeActualII43ScopedRationalReflection
  have action := compositeIII01SameActionAdmitsTwoAdequateConceptualOrigins
  refine ⟨⟨i,tag,seen,adequate⟩,action.2.2.2.2.2.2.1,action.2.2.2.2.2.2.2,
    compositeThroughIIIPersistence.III06 (3 : Nat) (taggedFinite 3 (by decide)),?_,?_⟩
  · rintro ⟨x,active,joy⟩
    have eq := compositeOnlyJoyToken 3 x true joy
    subst x
    rcases compositeFromSelf3EffectTargets 51 active.1 with e | e | e <;> omega
  · rintro ⟨x,active,desire⟩
    have eq : x = (120 : Nat) := desire.1.1
    subst x
    rcases compositeFromSelf3EffectTargets 120 active.1 with e | e | e <;> omega


/-- The same recorded sadness tests the two negative ethical
conclusions without assigning to it a positive passion relation. -/
theorem compositeIV53IV54NegativeEthicalClaimsNeedNotInferPassion :
    ¬ compositeEthicalVocabulary.VirtuousPower (3 : Nat) (52 : Nat) ∧
    ¬ compositePractical.reasonDirects (3 : Nat) (52 : Nat) ∧
    ¬ compositeAffect.Suffers (3 : Nat) (52 : Nat) := by
  have prior := compositeV33V34EternalLoveAndDatedSadnessNotSameClassification
  have derived := compositeEmbodied.noVirtueOrReasonFromIII59Conclusion compositeAffectionLayer
    compositeAffectiveRecall compositeAttribution compositeEthicalVocabulary compositePractical
    compositePracticalLaws compositeIII59ExcludesActiveSadnessWithoutPassiveBridge.1
    (3 : Nat) (52 : Nat) true prior.2.2.1
  exact ⟨derived.1,derived.2,prior.2.2.2.1⟩


/-- Register the date and outcome doubt of a single actual sadness
record; neither the date nor doubt is inferred from sadness. -/
def iv63SelectedFearDate :
    ThroughIIIEmbodied.TemporalImageCore compositeEmbodied compositeAffectionLayer where
  dated (h : Nat) i (t : Bool) r := h = 3 ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ t = true ∧ r = .future
  isolated _ _ _ _ := False
  bodilyAspect _ _ := true
  affectOf _ _ _ := (52 : Nat)
  b18IsolatedAspectTracksSameOccurrence _ _ _ _ _ _ _ _ _ _ impossible := impossible.elim

def iv63SelectedDoubt :
    ThroughIIIEmbodied.DatedDoubt compositeEmbodied compositeAffectionLayer iv63SelectedFearDate where
  doubtfulOutcome (h : Nat) i (t : Bool) := h = 3 ∧ i = (Sum.inl 8 : IdeaCoordinate) ∧ t = true
  unstable (h x : Nat) (t : Bool) := h = 3 ∧ x = 52 ∧ t = true

theorem compositeIV63RegisteredFearNotThisRationalMotive :
    compositeEmbodied.IsHopeOrFear compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      iv63SelectedFearDate iv63SelectedDoubt (3 : Nat) (52 : Nat) (Sum.inl 8) true .future .sadness ∧
    ¬ compositePractical.reasonDirects (3 : Nat) (52 : Nat) ∧
    ¬ compositeAffect.Suffers (3 : Nat) (52 : Nat) := by
  have recorded := compositeV33V34EternalLoveAndDatedSadnessNotSameClassification
  have fear : compositeEmbodied.IsHopeOrFear compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      iv63SelectedFearDate iv63SelectedDoubt (3 : Nat) (52 : Nat) (Sum.inl 8) true .future .sadness :=
    ⟨.inr rfl, recorded.2.2.1,
      (fun eq => EthicaPartIII.TimeReference.noConfusion eq),⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩
  have no := compositeEmbodied.IV63FearCannotBeRationalOriginFromIII59 compositeAffectionLayer
    compositeAffectiveRecall compositeAttribution compositeEthicalVocabulary compositePractical compositePracticalLaws
    compositeIII59ExcludesActiveSadnessWithoutPassiveBridge.1 iv63SelectedFearDate iv63SelectedDoubt
    (3 : Nat) (52 : Nat) (Sum.inl 8) true .future fear
  exact ⟨fear,no,recorded.2.2.2.1⟩


/-- Apply V.18's exact adequate-origin step to the positive
record for effect 106 while retaining sadness 52 in that same
person. No positive classification of 52 as passion is used. -/
theorem compositeV18SameOriginExcludesOnlyThatSadnessWithoutPassiveBridge :
    compositeNotion.isIdeaOfFeature (Sum.inr 4) (compositeDivineKnowledge.divineEssenceFeature (0 : Nat)) ∧
    ¬ compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (106 : Nat) true .sadness ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (52 : Nat) := by
  have base := compositeActualV18AdequateConceptionDoesNotReclassifySadness
  refine ⟨base.1,?_,base.2.2.2.1,base.2.2.2.2⟩
  exact compositeEmbodied.V18SameAdequateOriginFromIII59 compositeAffectionLayer
    compositeAffectiveRecall compositeAttribution compositeScopedAgency
    compositeIII59ExcludesActiveSadnessWithoutPassiveBridge.1
    (3 : Nat) (106 : Nat) (Sum.inr 4) true rfl trivial
    compositeActualII45ToII47DivineAspect.2.2.2.1 base.2.1 base.2.2.1


/-- Attribution as a subject's representation is extended here,
not God's efficient causal contribution to the sorrow. -/
def v18MisattributedRecall : EthicaPartIII.AffectiveRecall compositeImagination :=
  { compositeAffectiveRecall with attributesExternally := fun (h g x : Nat) (t : Bool) =>
      compositeAffectiveRecall.attributesExternally h g x t ∨
      (h = 3 ∧ g = 0 ∧ x = 52 ∧ t = true) }

def v18MisattributedAffect :
    ThroughIIIEmbodied.AffectAttribution compositeEmbodied compositeAffectionLayer v18MisattributedRecall where
  contribution := compositeContribution
  elicited := compositeElicited
  equalForce := compositeAttribution.equalForce
  b15Accidental := compositeAttribution.b15Accidental
  b15IdeaAccompanies h e y t el := .inl (compositeAttribution.b15IdeaAccompanies h e y t el)
  b16FeatureActivation := compositeAttribution.b16FeatureActivation
  b17DirectCauseAppearsAsSuch h z y t img seen cause :=
    .inl (compositeAttribution.b17DirectCauseAppearsAsSuch h z y t img seen cause)

theorem compositeV18GeneralAcquaintanceDoesNotAdequatelyExplainThisAttribution :
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inr 4) ∧
    compositeEmbodied.DirectedEpisode compositeAffectionLayer v18MisattributedRecall v18MisattributedAffect
      (3 : Nat) (0 : Nat) (52 : Nat) true .sadness ∧
    (∀ J : ThroughIIIEmbodied.AdequateDivineContemplation compositeEmbodied compositeAffectionLayer
      v18MisattributedRecall v18MisattributedAffect compositeScopedAgency compositeCommonLayer
      compositeEssenceLaws compositeDivineKnowledge,
      ¬ J.regardsGodThroughAdequacy (3 : Nat) (0 : Nat) (52 : Nat) true) := by
  have known := compositeActualII45ToII47DivineAspect.2.2.2.1
  have described : compositeEmbodied.DirectedEpisode compositeAffectionLayer
      v18MisattributedRecall v18MisattributedAffect (3 : Nat) (0 : Nat) (52 : Nat) true .sadness :=
    ⟨compositeActualIII42ExpectedResponseNotRecipientOrGift.1,.inr ⟨rfl,rfl,rfl,rfl⟩⟩
  refine ⟨known,compositeCommonSeedAdequate,described,?_⟩
  intro J regard
  exact compositeEmbodied.V18FromIII59Conclusion compositeAffectionLayer
    v18MisattributedRecall v18MisattributedAffect compositeScopedAgency compositeCommonLayer
    compositeEssenceLaws compositeDivineKnowledge J.regardsGodThroughAdequacy J.sameEffectFollowsFromThisDivineIdea
    compositeIII59ExcludesActiveSadnessWithoutPassiveBridge.1
    (3 : Nat) (0 : Nat) true rfl trivial (mixedGodAt (O := Bool))
    (52 : Nat) regard described


/-- IV.36 and IV.37 can be realized on the two-person carrier while
the other person's actual rational work remains a distinct act.
Holding the good, and aiming at the other's good, neither places
that person nor their separate product among causes of this operation. -/
theorem dualV20SharedGoodAndConcernDoNotSupplyThisJointContribution :
    (dualEssenceThroughII13 True).cognitiveCandidate (3 : Nat) (Sum.inl 0) ∧
    (dualEssenceThroughII13 True).cognitiveCandidate (107 : Nat) (Sum.inl 0) ∧
    DualGuardedConcern True (fun h k i e => h = 3 ∧ k = 107 ∧ i = Sum.inr 0 ∧ e = 106)
      3 107 (Sum.inr 0) ∧
    GuardedReasonAt True 107 111 (Sum.inr 0) ∧
    (∀ c : Nat, (c = 107 ∨ c = 111) →
      ¬ featureConceptualEdgeBase.causes c (.operation (106 : Nat) true)) := by
  have first := dualGuardedIV36SharedCognitiveMaximumOnSameScope True 3 (.inl rfl)
  have second := dualGuardedIV36SharedCognitiveMaximumOnSameScope True 107 (.inr rfl)
  have concern := dualGuardedIV37SharedReasonStillNeedsActualPlan True
  refine ⟨first.1,second.1,concern.1,concern.2.2,?_⟩
  intro c names cause
  change (((c = 0 ∨ (3 ≤ (106 : Nat) ∧ c = occurrenceNext 106)) ∨
      (c = 4 ∧ (106 : Nat) = 4 ∧ true = false)) ∨
      ((106 : Nat) = 4 ∧ true = true ∧ (c = 4 ∨ c = 120))) at cause
  have next : occurrenceNext 106 = 110 := rfl
  rw [next] at cause
  rcases names with rfl | rfl <;> rcases cause with ((bad | ⟨_,bad⟩) | ⟨_,bad,_⟩) | ⟨bad,_⟩ <;> omega


/-- These are comparison records for the same operation, not
two newly asserted affect episodes. Interpret the strength of a
record as the count of the two specified positive contributors. -/
def v08ActualSupport (e c : Nat) : Prop :=
  (e = 90 ∧ c = 120) ∨ (e = 91 ∧ (c = 120 ∨ c = 108))

def v08ActualCount (e : Nat) : Nat := if e = 90 then 1 else if e = 91 then 2 else 0

def v08RecordedJointCauses : ThroughIIIEmbodied.ConcurrentAffectCauses compositeEmbodied where
  explainsAsJointCause (e : Nat) (o : Bool) (S : Nat → Prop) :=
    o = true ∧ (e = 90 ∨ e = 91) ∧ (∀ x, S x ↔ v08ActualSupport e x) ∧
      ∀ x, S x → featureConceptualEdgeBase.causes x (.operation (4 : Nat) o)
  jointPowerGrows (_ : Bool) (S T : Nat → Prop) := ∃ c, T c ∧ ¬ S c
  strongerInSameRespect (_ : Bool) (f e : Nat) := v08ActualCount e < v08ActualCount f
  strictEffectiveAddition _ _ _ _ _ c _ _ _ present absent _ := ⟨c,present,absent⟩
  increaseReachesThisAffect := by
    intro e f o S T old fresh grows
    obtain ⟨c,inc,notOld⟩ := grows
    have there := (fresh.2.2.1 c).mp inc
    have absent : ¬ v08ActualSupport e c := fun s => notOld ((old.2.2.1 c).mpr s)
    rcases old.2.1 with rfl | rfl <;> rcases fresh.2.1 with rfl | rfl
    · exact (absent there).elim
    · decide
    · have c120 : c = (120 : Nat) := by simpa [v08ActualSupport] using there
      exact (absent (.inr ⟨rfl,.inl c120⟩)).elim
    · exact (absent there).elim

theorem compositeV08ActualContributorCanEnterThePositiveComparison :
    v08RecordedJointCauses.jointPowerGrows true
      (fun c : Nat => c = 120) (fun c : Nat => c = 120 ∨ c = 108) ∧
    v08RecordedJointCauses.strongerInSameRespect true (91 : Nat) (90 : Nat) := by
  have actual := compositeActualV08JointContributorsOfOneOperation.1
  have first (c : Nat) : (c = 120) ↔ v08ActualSupport 90 c := by
    simp [v08ActualSupport]
  have second (c : Nat) : (c = 120 ∨ c = 108) ↔ v08ActualSupport 91 c := by
    simp [v08ActualSupport]
  exact compositeEmbodied.V08 v08RecordedJointCauses (90 : Nat) (91 : Nat) true
    (fun c : Nat => c = 120) (fun c : Nat => c = 120 ∨ c = 108) (108 : Nat)
    ⟨rfl,.inl rfl,first,fun c inS => (actual c (.inl inS)).1⟩
    ⟨rfl,.inr rfl,second,fun c inT => (actual c inT).1⟩
    (fun _ c => .inl c) (.inr rfl) (by decide)
    (fun c known => taggedFinite c (by rcases known with rfl | rfl <;> decide))


/-- Hold the actually registered physical contributors fixed. A
chosen affect measure can still give the fresh cause zero weight
in this respect. Counting contributors is an additional reading. -/
def v08DesignatedWeight (added c : Nat) : Nat :=
  if c = 120 then 4 else if c = 108 then added else 0

theorem compositeV08SameContributorNeedsPositiveWeightInTheComparison :
    featureConceptualEdgeBase.causes (120 : Nat) (.operation (4 : Nat) true) ∧
    featureConceptualEdgeBase.causes (108 : Nat) (.operation (4 : Nat) true) ∧
    ∀ added : Nat,
      (([120].map (v08DesignatedWeight added)).sum <
        (([120] ++ [108]).map (v08DesignatedWeight added)).sum ↔ 0 < added) := by
  have known := compositeActualV08JointContributorsOfOneOperation.1
  refine ⟨(known 120 (.inl rfl)).1,(known 108 (.inr rfl)).1,?_⟩
  intro added
  exact (ThroughIIIEmbodied.V08AdditiveNewCauseExactlyPositive (v08DesignatedWeight added)
    [120] [108]).trans (by simp [v08DesignatedWeight])


/-- A retained depiction of the other person's joy is not yet a
depiction of that other person enjoying this same object. -/
def v20SharedPicture (matched : Prop) :
    ThroughIIIEmbodied.EarlierScopedImitation compositeEmbodied compositeAffectionLayer
      compositeAffectiveRecall compositeAttribution :=
  { compositeEarlierImitation with
    depictsCause := fun h i e z t => compositeEarlierImitation.depictsCause h i e z t ∧ matched
    attributedCauseInSameImage h b e o i y x z t k neutral cause picture kind felt :=
      compositeEarlierImitation.attributedCauseInSameImage h b e o i y x z t k neutral cause.1 picture kind felt }

def v20ShareSupport (matched : Prop) (w : featureConceptualEdgeBase.Case) : Prop :=
  compositeOldSupport w ∧ matched ∧
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (120 : Nat) false .joy

theorem compositeV20SameObjectDepictionSuppliesAdditionalSupportOnly :
    compositeEmbodied.AffectiveOrientation compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (120 : Nat) false .joy ∧
    v20ShareSupport True featureConceptualEdgeBase.actualCase ∧
    ¬ v20ShareSupport False featureConceptualEdgeBase.actualCase ∧
    (∃ i, featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) false ∧
      compositeImagination.presentsAsHere (3 : Nat) (108 : Nat) i false ∧
      (v20SharedPicture False).depictsAffect (3 : Nat) i (108 : Nat) (110 : Nat) false .joy ∧
      ¬ (v20SharedPicture False).depictsCause (3 : Nat) i (108 : Nat) (120 : Nat) false) := by
  have initial : compositeImagination.affectAt (4 : Nat) (108 : Nat) false false :=
    ⟨compositeOperation108.bodily.1,.inr (.inl rfl),.inl rfl⟩
  have matchedSupport := compositeEmbodied.III31JoyAtEarlierNeutrality compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution (v20SharedPicture True) compositeOldSupport (v20ShareSupport True)
    (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) (110 : Nat) (120 : Nat) false false
    rfl trivial (mixedGodAt (O := Bool)) compositeOperation108.own
    (compositeBodyAt 108 (by decide) rfl) initial (fun z => z) ⟨rfl,rfl,rfl,initial.1⟩
    (compositeNoStrictlyEarlierStageInRecordedModel 3 108) (compositeNoStrictlyEarlierStageInRecordedModel 3 120)
    (fun _ rep _ => ⟨⟨rfl,rep.1,rfl,rfl,rfl,rfl⟩,⟨rfl,rep.1,rfl,rfl,rfl⟩,trivial⟩)
    rfl (fun joy => ⟨rfl,trivial,joy⟩)
  obtain ⟨i,x,rep,here,_,_⟩ := compositeActualIII27EarlierNeutralityWithCurrentJoy.1
  exact ⟨compositeActualIII27EarlierNeutralityWithCurrentJoy.2.1,matchedSupport.2.2,
    fun no => no.2.1, i,rep,here,⟨rfl,rep.1,rfl,rfl,rfl,rfl⟩,fun no => no.2⟩


/-- Index the two previously checked depictions by the same
designated comparison-good label, not a newly proved identity of the depicted goods,
while retaining the protect/exclude stance of each record. -/
def v20DepictedEnjoyment (h other good effect : Nat) (t : Bool) : Prop :=
  good = 120 ∧ (compositeSocialPresentation.depictsJoy .protect h other effect t ∨
    compositeSocialPresentation.depictsJoy .exclude h other effect t)

theorem compositeV20NoEnvyInThisJoyDoesNotExcludeTheOtherSadResponse :
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    v20DepictedEnjoyment (3 : Nat) (108 : Nat) (120 : Nat) (51 : Nat) true ∧
    ¬ compositeEmbodied.EnviesThisDepictedEnjoyment compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      v20DepictedEnjoyment (3 : Nat) (108 : Nat) (120 : Nat) (51 : Nat) true ∧
    compositeEmbodied.EnviesThisDepictedEnjoyment compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      v20DepictedEnjoyment (3 : Nat) (108 : Nat) (120 : Nat) (52 : Nat) true := by
  have seen := compositeActualIII21III23SocialDirectionInOneImage
  exact ⟨seen.1,⟨rfl,.inl seen.2.2.1⟩,
    compositeEmbodied.V20NoEnvyInThisEnjoyedResponse compositeAffectionLayer compositeAffectiveRecall
      compositeAttribution v20DepictedEnjoyment (3 : Nat) (108 : Nat) (120 : Nat) (51 : Nat) true seen.1,
    ⟨⟨rfl,.inr seen.2.2.2.2.2⟩,seen.2.1⟩⟩

/-- The finite person's recorded attempt to be loved back does not
produce the other person's act. Unlike V.19's divine scope, this
finite comparison excludes a return only in this registered carrier. -/
theorem compositeIII33ReciprocalAimDoesNotEntailActualReturn :
    (compositePresentedReciprocal True).seeksOtherLove (3 : Nat) (108 : Nat) false ∧
    ¬ ∃ (x : Nat) (t : Bool),
      compositeEmbodied.DirectedEpisode compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (108 : Nat) (3 : Nat) x t .joy := by
  refine ⟨compositeActualIII33SamePromotionWithoutOrWithReciprocalAim.2.2.2,?_⟩
  rintro ⟨x,t,returned⟩
  have seen : compositeExperienced 108 x t := returned.1.1
  exact (by decide : (108 : Nat) ≠ 3) seen.1


/-- Register both renderings as presently available, keeping the
intentions derived from the existing affect and presentation data. -/
def v19FiniteOpposedAim :
    EthicaClosed.ThroughIIIEmbodied.PresentedPracticalAim compositeEmbodied compositeAffectionLayer
      compositePresentedPower compositePresentedEffort where
  sameResultAvailable  (h v : Nat) (t : Bool) := h = (3 : Nat) ∧ (v = 108 ∨ v = 120) ∧ t = true
  aimsToProduce (h v : Nat) (t : Bool) := (h = (3 : Nat) ∧ (v = 108 ∨ v = 120) ∧ t = true) ∧
    compositePresentedEffort.tendsTowardImage h v t
  tendingTowardsAvailableResultSuppliesAim _ _ _ tendency ready := ⟨ready,tendency⟩

def v19FiniteOpposedRemoval :
    EthicaClosed.ThroughIIIEmbodied.PresentedRemovalMeaning compositeEmbodied compositeAffectionLayer
      compositePresentedPower compositePresentedEffort v19FiniteOpposedAim where
  removalOutcome := compositeRemovalOutcomeMeaning true
  aimsToRemove h e t := ∃ v, compositeRemovalOutcomeMeaning true h v e t ∧
    v19FiniteOpposedAim.aimsToProduce h v t
  removalMeansTargetsSameObject _ v _ _ meaning aim := ⟨v,meaning,aim⟩

/-- III.17's two opposite feelings can support opposite aims at the
same finite target via III.28. This is not a single unified plan or
a claim about the divine beloved of V.19. -/
theorem compositeIII28OppositeAimsCanCoexistAtOneTarget :
    v19FiniteOpposedAim.aimsToProduce (3 : Nat) (108 : Nat) true ∧
    v19FiniteOpposedRemoval.aimsToRemove (3 : Nat) (108 : Nat) true := by
  have path := compositeActualIII19III20OneImageTwoResponseTokens
  have old := compositeActualIII17SameObjectOpposedOrientations
  have source : compositeAffectiveRecall.attributesExternally (3 : Nat) (120 : Nat) (51 : Nat) true :=
    .inl ⟨.inl rfl,rfl,path.2.2.1.1⟩
  have keep := compositeEmbodied.III28PresentedPromote compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates
    v19FiniteOpposedAim (3 : Nat) (0 : Nat) (4 : Nat) (108 : Nat) false true
    rfl (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool)) compositeOperation108.own
    (compositeBodyAt 108 (by decide) rfl) compositeOperation108.bodily (fun no => no)
    old.1 ⟨rfl,.inl rfl,rfl⟩
  have remove := compositeEmbodied.III28PresentedRemove compositeAffectionLayer compositeAffectiveRecall
    compositeAttribution compositePresentedPower compositePresentedEffort compositePresentedFates
    v19FiniteOpposedAim v19FiniteOpposedRemoval (3 : Nat) (0 : Nat) (4 : Nat)
    (108 : Nat) (51 : Nat) (120 : Nat) false true true rfl (taggedFinite 3 (by decide)) (mixedGodAt (O := Bool))
    compositeOperation108.own (compositeBodyAt 108 (by decide) rfl) (compositeBodyAt 120 (by decide) rfl)
    compositeOperation108.bodily (fun no => no) compositeOperation120.bodily (fun no => no) old.2.1
    ⟨path.1,rfl,path.2.2.1.1⟩ source ⟨rfl,.inr rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨keep,remove⟩


/-- The routes to the opposite aims use two actual affect episodes.
Neither of their tokens is the other's destroyer in this carrier.
Thus, the two intentions are not a witness for the destruction
premise required for applying III.5. -/
theorem compositeIII28OppositeAimsDoNotWitnessDestruction :
    v19FiniteOpposedAim.aimsToProduce (3 : Nat) (108 : Nat) true ∧
    v19FiniteOpposedRemoval.aimsToRemove (3 : Nat) (108 : Nat) true ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (52 : Nat) true .sadness ∧
    ¬ compositeConatus.destroys (51 : Nat) (52 : Nat) ∧
    ¬ compositeConatus.destroys (52 : Nat) (51 : Nat) := by
  have aims := compositeIII28OppositeAimsCanCoexistAtOneTarget
  have old := compositeActualIII17SameObjectOpposedOrientations
  obtain ⟨x,joy,_⟩ := old.1
  obtain ⟨y,sad,_⟩ := old.2.1
  have eqX := compositeOnlyJoyToken 3 x true joy
  have eqY := compositeOnlySadnessToken 3 y true sad
  subst x
  subst y
  exact ⟨aims.1,aims.2,joy,sad,
    fun kill => (by decide : (51 : Nat) ≠ occurrenceNext 52) kill.2.2.2,
    fun kill => (by decide : (52 : Nat) ≠ occurrenceNext 51) kill.2.2.2⟩

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII28OppositeAimsDoNotWitnessDestruction


/-- Two bodily occurrences have an adequate shared aspect and an
immanent explanation, but the selected moment has only one recorded
joy episode. Thus no irreflexive strength ordering on these episodes
can make the two occurrences a strict V.15 joy comparison. -/
theorem compositeV15AdequateAspectsDoNotGiveTwoStrictlyOrderedJoys :
    (∀ o : Bool, ∃ (e : Nat) (i q : IdeaCoordinate),
      compositeMotion.jointlyDeterminesEffect (4 : Nat) e o ∧
      featureConceptualEdgeBase.ConceivedThroughGod (0 : Nat) e ∧
      featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) o ∧
      compositeNotion.isIdeaOfFeature q (compositeDivineKnowledge.divineEssenceFeature (0 : Nat)) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) q ∧
      featureConceptualEdgeEpisode.AdequateIdea q ∧ i ≠ q) ∧
    compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
      (3 : Nat) (51 : Nat) true .joy ∧
    (∀ stronger : Nat → Nat → Prop, (∀ x, ¬ stronger x x) →
      ¬ ∃ x y, compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
        (3 : Nat) x true .joy ∧
        compositeEmbodied.Felt compositeAffectionLayer compositeAffectiveRecall compositeAttribution
          (3 : Nat) y true .joy ∧ stronger y x) := by
  have joy := compositeActualIII19III20OneImageTwoResponseTokens.2.2.1
  refine ⟨?_,joy,?_⟩
  · intro o
    obtain ⟨e,i,q,joint,conceived,_,_,rep,feature,seen,adequate,different⟩ :=
      compositeActualV14AdequateAspectAndImmanentDependence o
    exact ⟨e,i,q,joint,conceived,rep,feature,seen,adequate,different⟩
  · rintro stronger irrefl ⟨x,y,jx,jy,more⟩
    have ex := compositeOnlyJoyToken 3 x true jx
    have ey := compositeOnlyJoyToken 3 y true jy
    subst x
    subst y
    exact irrefl 51 more


/-- Static register for the already realized adequate effect.
The two switches are a joy observation and a conceived-cause
attribution; neither edits the physical or intellectual causal graph. -/
def v15NewJoyReport (reported : Bool) (h x : Nat) (t : Bool) : Prop :=
  h = 3 ∧ x = 106 ∧ t = true ∧ reported = true

theorem v15OldExperienceUnderCue (reported : Bool) (h e x : Nat) (t : Bool)
    (cue : compositeCue e x) (record : compositeExperienced h x t ∨ v15NewJoyReport reported h x t) :
    compositeExperienced h x t := by
  rcases record with old | fresh
  · exact old
  · have hx := fresh.2.1
    rcases cue with p | p <;> rcases p.2 with id | id <;> omega

def v15AttestedRecall (reported referred : Bool) : EthicaPartIII.AffectiveRecall compositeImagination where
  experienced h x t := compositeExperienced h x t ∨ v15NewJoyReport reported h x t
  cue := compositeCue
  efficientSource := compositeEfficientAffectSource
  attributesExternally h g x t := compositeAffectiveRecall.attributesExternally h g x t ∨
    (h = (3 : Nat) ∧ g = (0 : Nat) ∧ x = (106 : Nat) ∧ t = true ∧ referred = true)
  appetitive := compositeAffectiveRecall.appetitive
  appetiteAware := compositeAffectiveRecall.appetiteAware
  b14RecallOfCueReinstatesAffect := by
    intro h b e d x y u t o p ordered left right ex dy xBefore yBefore xNow recall
    exact .inl (compositeAffectiveRecall.b14RecallOfCueReinstatesAffect h b e d x y u t o p
      ordered left right ex dy (v15OldExperienceUnderCue reported h e x u ex xBefore)
      (v15OldExperienceUnderCue reported h d y u dy yBefore)
      (v15OldExperienceUnderCue reported h e x t ex xNow) recall)

theorem v15CueNeverOnAct (e x : Nat) (cue : compositeCue e x) : x ≠ 106 := by
  rintro rfl
  simp [compositeCue] at cue

def v15AttestedContribution (h y : Nat) (t : Bool) : ThroughIIIEmbodied.Direction :=
  if y = 106 then .joy else compositeContribution h y t

def v15AttestedAffect (reported referred : Bool) :
    ThroughIIIEmbodied.AffectAttribution compositeEmbodied compositeAffectionLayer
      (v15AttestedRecall reported referred) where
  contribution := v15AttestedContribution
  elicited := compositeElicited
  equalForce := compositeAttribution.equalForce
  b15Accidental := by
    intro h b e d x y u t o p left right ex dy recall direct neutral hx hy indirect
    have diff := v15CueNeverOnAct e x ex
    have oldNeutral : compositeContribution h x t = .neutral := by
      have newNeutral : v15AttestedContribution h x t = .neutral := neutral
      simpa only [v15AttestedContribution,if_neg diff] using newNeutral
    exact compositeAttribution.b15Accidental h b e d x y u t o p left right ex dy recall direct oldNeutral
      (v15OldExperienceUnderCue reported h e x t ex hx)
      (v15OldExperienceUnderCue reported h d y t dy hy) indirect
  b15IdeaAccompanies h e y t el := .inl (compositeAttribution.b15IdeaAccompanies h e y t el)
  b16FeatureActivation h e z f y t elicited ec zc img :=
    let old := compositeAttribution.b16FeatureActivation h e z f y t elicited ec zc img
    ⟨.inl old.1,old.2⟩
  b17DirectCauseAppearsAsSuch := by
    intro h z y t img seen cause
    have old : compositeExperienced h y t := by
      rcases seen with ex | new
      · exact ex
      · have hy := new.2.1
        rcases cause with direct | direct <;> omega
    exact .inl (compositeAttribution.b17DirectCauseAppearsAsSuch h z y t img old cause)

/-- At the actual, adequately caused effect 106, the ordinary
Definition 6 classification tracks two independent attestations.
It is not obtained by retyping the external joy 51, and neither
attestation entails an efficient source for this affect record. -/
theorem compositeV15RealizedAdequateEffectStillNeedsJoyAndCauseReports (reported referred : Bool) :
    compositeNotion.isIdeaOfFeature (Sum.inr 4) (compositeDivineKnowledge.divineEssenceFeature (0 : Nat)) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inr 4) (106 : Nat) ∧
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    (compositeEmbodied.DirectedEpisode compositeAffectionLayer (v15AttestedRecall reported referred)
      (v15AttestedAffect reported referred) (3 : Nat) (0 : Nat) (106 : Nat) true .joy ↔
      reported = true ∧ referred = true) ∧
    ¬ (v15AttestedRecall reported referred).efficientSource (0 : Nat) (106 : Nat) := by
  have base := compositeActualV18AdequateConceptionDoesNotReclassifySadness
  refine ⟨base.1,base.2.2.1,compositeActualIII01III03ScopedOrigins.1,?_,?_⟩
  · constructor
    · rintro ⟨⟨rec,_⟩,src⟩
      refine ⟨?_,?_⟩
      · rcases rec with old | new
        · have casesOnToken := old.2
          rcases casesOnToken with eq | eq
          · omega
          · rcases eq with j | s <;> omega
        · exact new.2.2.2
      · rcases src with old | new
        · exact False.elim (compositeV15TwoComparabilityObstructions.2 3 106 true old)
        · exact new.2.2.2.2
    · rintro ⟨seen,source⟩
      exact ⟨⟨.inr ⟨rfl,rfl,rfl,seen⟩,rfl⟩,.inr ⟨rfl,rfl,rfl,rfl,source⟩⟩
  · rintro (ca | ca)
    · exact (by decide : (0 : Nat) ≠ 120) ca.1
    · exact (by decide : (0 : Nat) ≠ 108) ca.1


/-- Record the experience of the same act, but retain the original
contribution classifier. In particular a neutral observation is
not automatically recoded as joy. -/
def iii53ExperienceWithoutPositiveContribution :
    ThroughIIIEmbodied.AffectAttribution compositeEmbodied compositeAffectionLayer
      (v15AttestedRecall true false) where
  contribution := compositeContribution
  elicited := compositeElicited
  equalForce := compositeAttribution.equalForce
  b15Accidental := by
    intro h b e d x y u t o p left right ex dy recall direct neutral hx hy indirect
    exact compositeAttribution.b15Accidental h b e d x y u t o p left right ex dy recall direct neutral
      (v15OldExperienceUnderCue true h e x t ex hx)
      (v15OldExperienceUnderCue true h d y t dy hy) indirect
  b15IdeaAccompanies := (v15AttestedAffect true false).b15IdeaAccompanies
  b16FeatureActivation := (v15AttestedAffect true false).b16FeatureActivation
  b17DirectCauseAppearsAsSuch := (v15AttestedAffect true false).b17DirectCauseAppearsAsSuch

/-- The exact one-level reflection of this bodily percept is an
adequate cause of the registered act. The total power rises, and
the act can be recorded as experienced while retaining its original
zero signed contribution. The rise alone is not joy of that act. -/
theorem compositeIII53MediatedSelfActCanBeExperiencedWithoutItsJoy :
    compositeSelfKnowledge.knowsSelf (3 : Nat) ∧
    featureConceptualEdgeBase.ideatum (Sum.inl 219) =
      .existence (featureConceptualEdgeEpisode.ideaMode (Sum.inl 8)) ∧
    featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 219) ∧
    featureConceptualEdgeEpisode.AdequateIdea (Sum.inl 219) ∧
    compositeScopedAgency.causedThroughIdea (3 : Nat) (Sum.inl 219) (106 : Nat) ∧
    compositeAffect.Acts (3 : Nat) (106 : Nat) ∧
    compositeAffect.capacityAt (3 : Nat) false < compositeAffect.capacityAt (3 : Nat) true ∧
    (v15AttestedRecall true false).experienced (3 : Nat) (106 : Nat) true ∧
    compositeSignedContribution (106 : Nat) = 0 ∧
    ¬ compositeEmbodied.Felt compositeAffectionLayer (v15AttestedRecall true false)
      iii53ExperienceWithoutPositiveContribution (3 : Nat) (106 : Nat) true .joy := by
  have known := compositeActualII22ProperReflection.2.1
  have origin := compositeIV15TrueAdequateEvaluationDoesNotIdentifyDesire
  refine ⟨compositeActualII23MediatedSelf.1,rfl,known,origin.2.1,
    origin.2.2.1,origin.2.2.2.1,compositeActualIII11OperationDirection.2.2.1,
    .inr ⟨rfl,rfl,rfl,rfl⟩,rfl,?_⟩
  intro j
  have label : ThroughIIIEmbodied.Direction.neutral = .joy := j.2
  exact ThroughIIIEmbodied.Direction.noConfusion label


/-- The two actual operations and distinct external contributors
remain distinguishable. But II.22 sends both occurrences to the
same recorded reflective token, so a clarity order that sees only
that token cannot support a strict comparison. -/
theorem compositeV15OneReflectedTokenCannotRankBothOperations :
    compositeMotion.jointlyDeterminesEffect (4 : Nat) (108 : Nat) false ∧
    compositeMotion.jointlyDeterminesEffect (4 : Nat) (120 : Nat) true ∧
    (∀ o : Bool, ∃ (i j : IdeaCoordinate),
      featureConceptualEdgeEpisode.occurrenceRepresentedBy i (4 : Nat) o ∧
      featureConceptualEdgeBase.ideatum j = .existence (featureConceptualEdgeEpisode.ideaMode i) ∧
      featureConceptualEdgeEpisode.perceivesOccurrenceIdea (3 : Nat) j) ∧
    (∀ (score : IdeaCoordinate → Nat) (i₁ i₂ j₁ j₂ : IdeaCoordinate),
      featureConceptualEdgeEpisode.occurrenceRepresentedBy i₁ (4 : Nat) false →
      featureConceptualEdgeEpisode.occurrenceRepresentedBy i₂ (4 : Nat) true →
      featureConceptualEdgeBase.ideatum j₁ = .existence (featureConceptualEdgeEpisode.ideaMode i₁) →
      featureConceptualEdgeBase.ideatum j₂ = .existence (featureConceptualEdgeEpisode.ideaMode i₂) →
      (¬ score j₁ < score j₂) ∧ (¬ score j₂ < score j₁)) := by
  refine ⟨compositeOperation108.bodily.1,compositeOperation120.bodily.1,?_,?_⟩
  · intro o
    obtain ⟨b,own,joint⟩ := compositeC.II22 compositeReflection compositeMeta
      (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
    have b4 : b = (4 : Nat) := own.2
    subst b
    obtain ⟨i,j,rep,_,_,tag,_,_,_,seen,_⟩ := joint o rfl
    exact ⟨i,j,rep,tag,seen⟩
  · intro score i₁ i₂ j₁ j₂ rep₁ rep₂ tag₁ tag₂
    have p₁ : i₁ = (Sum.inl 8 : IdeaCoordinate) := rep₁.1
    have p₂ : i₂ = (Sum.inl 8 : IdeaCoordinate) := rep₂.1
    subst i₁
    subst i₂
    have q₁ := existenceTag j₁ 219 tag₁
    have q₂ := existenceTag j₂ 219 tag₂
    subst j₁
    subst j₂
    exact ⟨Nat.lt_irrefl _,Nat.lt_irrefl _⟩


end EthicaClosed.Audit.CompositeRecall

#print axioms EthicaClosed.Audit.CompositeRecall.featureFullIBridges
#print axioms EthicaClosed.Audit.CompositeRecall.featureJointThroughII13
#print axioms EthicaClosed.Audit.CompositeRecall.featureJointII13ActualDistinctIdea

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualBodyIdeaII15

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualDualOperationCoverageII14
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII14DoesNotIndividuateTwoPercepts

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualPresenceMediated
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII21DistinctReflection

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII22ProperReflection
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII23MediatedSelf


#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualDelayedTraceAndAssociation

#print axioms EthicaClosed.Audit.CompositeRecall.compositeTwoDistinctExternalContributorsSamePercept
#print axioms EthicaClosed.Audit.CompositeRecall.compositeUnrestrictedII16cDiversityExceedsActualScope



#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII24II25Histories

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII27II28LimitedExplanation
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII26DatedSpliceRequiresExtraExistenceEdge

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII29ReflectionDoesNotSupplyMissingBasis

#print axioms EthicaClosed.Audit.CompositeRecall.compositeDatedOperationStillDoesNotGiveCompleteExternalExplanation

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII30II31DurationLimits

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII32ToII36TruthAndError

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII39II40CommonNotion
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII37BodySeparabilityIsAbsent


#print axioms EthicaClosed.Audit.CompositeRecall.compositeII49ScholiumThreeContexts

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII41II42DistinctRoutes


#print axioms EthicaClosed.Audit.CompositeRecall.compositeII44ActualReasonedIdeaHasEssenceTarget

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII45ToII47DivineAspect

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII49UnrestrictedVolitionBridgeImpossible

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII48ConstitutiveOperationChain

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII43ScopedRationalReflection
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII49ScopedConceptIndividuation
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII49TwoDistinctActsInSameSubject
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII40AndIII01Scope
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII01DirectAgencyBridgeImpossible

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII04ToIII08PersistentBodyAndTerminatedStimulus

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII01III03ScopedOrigins

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII02NoCrossDetermination

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII09EffortAcrossIdeaKinds

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII10UnrestrictedCooccurrenceImpossible

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII11OccurrenceIsNotOwnBodyExistenceCause

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII14III15RecalledJoy

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualRecalled108IsAnImage

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII16SharedFeatureIsNotCause

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII07OperationHasNoOrdinaryIdeaTag

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII18SameOperationForIsolatedViews

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII18ImageStableAcrossDatesDespiteDoubt

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII18OldIsolationDisallowsActualDate

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII11OperationDirection

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII12AttractionToAbsentImage

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII13NoActualBlockingCounterimage

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV01TrueIdeaPreservesPositiveContent

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV08ConsciousGoodDoesNotEndPassivity

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV03NoAdequateOriginOfOldPassiveEffect

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV03SameEffectTransferMustBeRestricted

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV04FiniteMindIsExposed

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV22cReasonedActionHasUtilityBasis

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV22V23SameBodyEssence

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV21RecallRequiresEnduringBody

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV29ToV31SameAdequateSeed

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV35V36SameDerivationDifferentIdeas

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV36cRestrictedToThisMind

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV42WithAndWithoutCoupling

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV05TwoNaturesNotOwnCauseAlone

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV06NotEveryStrongerCauseIsBodilyContributor

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV03RegulationWithDistinctEffects

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV07ScopedCountermeasure

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII17SameObjectOpposedOrientations

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII15MereCooccurrenceDoesNotTransfer

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV08IdeaOnlyValenceCannotSeparateOperations

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII17OppositionDoesNotGiveIV07Restraint

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV08ScopedObstruction

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV07IndependentOrders
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV07SameIdeaNoStrictComparison
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI01
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI02
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI03
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI04
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI05
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI06
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI07
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI08
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI09
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI10
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI11
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI12
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI13
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI14
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI15
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI16
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI17
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI18
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI19
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI20
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI21
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI22
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI23
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI24
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI25
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI26
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI27
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI28
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI29
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI30
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI31
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI32
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI33
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI34
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI35
#print axioms EthicaClosed.Audit.CompositeRecall.compositePartI36

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII01II02DistinctAttributes

#print axioms EthicaClosed.Audit.CompositeRecall.featureJointII03

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII04UniqueComprehensiveIdea
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII05II06FormalAndBodilyCauses
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII07AlignedExistenceTargets
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII09II12SameCausalAndPerceptualAnchor
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII10II11SubstanceAndPrimaryIdeaDistinct

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII09FormalChain

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII09SameIdeaHasThoughtCauseAndFormalChain
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII20ReflectsPrimaryFormalMode
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualII38IndependentCommonFeatureAccess

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII19III20OrientationNotBodilyExercise

#print axioms EthicaClosed.Audit.CompositeRecall.featureJointII08ActualBody

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII19LovedAbsentImageStillSupportsEffort
#print axioms EthicaClosed.Audit.CompositeRecall.compositeOldImageEffortIdentityImpossible

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII19PreservationOnly
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII19III20NoSameDestructionAffect

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII19III20OneImageTwoResponseTokens

#print axioms EthicaClosed.Audit.CompositeRecall.compositeComparisonAttends
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV09IV10ViewpointComparisons
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV11IV12FourViewpoints

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV12cSameEpisodeAcrossFourViews
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualAbsenceDoesNotGiveMetaphysicalContingency
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV09ImageAndAffectOrdersIndependent

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV13RecalledPastAndContingency

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV18RecalledJoyDoesNotSupplyEfficientSource

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV16IV17CurrentImageNotYetConsciousEvaluation

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV01NotAnOrderOfTwoContemplatedOperations
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV02DetachedAttentionKeepsJoy
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV04SharedAspectOfBothOperations

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV05SameJoyFourCausalReadings
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV07AbsenceIsNotBlockedPresence

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV06ChainDoesNotCompleteThePercept

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV08JointContributorsOfOneOperation
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV08V09AdditionAndRedistributionDiffer
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV09SameJoyUnderRedistributedAttention

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV13OneRecallNotTwo

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV14AdequateAspectAndImmanentDependence
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV15TwoComparabilityObstructions
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV17TruthOfPerceptNotAdequacy
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV17ImpassiveWithoutGlobalTruthBridge

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV18AdequateConceptionDoesNotReclassifySadness
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV19OrdinaryReciprocationExcluded
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV20OrdinaryExistingLoveNotGiven
#print axioms EthicaClosed.Audit.CompositeRecall.compositeJoinedKnowledgeBridges
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV28OneRationalSeedAndOneIntuitiveConclusion

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV24AttributeOfTargetAndOfSeedAreNotIdentical
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV25IntuitiveActKeepsOwnEffort
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV26EpistemicStagesShareOneIntuitiveEnd
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV27ThirdKindAndItsOwnAdequateReflection

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII21III23SocialDirectionInOneImage
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII22III24SameAttributedThirdParty

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII25III26ResponseTokensNotPresentedExternalBodies

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII25III26ResponseAndContentSeparate

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV49SelfPredicationOfSamePraise

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV14SameTruthAndEvaluationNeedNotRestrain
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV15TrueAdequateEvaluationDoesNotIdentifyDesire

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII27EarlierNeutralityWithCurrentJoy
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII28AimNotLaterExistence

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII29AimForReviewedActNotAction
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII30PriorDeedKeepsSelfAttributionScoped

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII31SocialReasonNoNewCase
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII33SamePromotionWithoutOrWithReciprocalAim

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII32EarlierRivalBookingNotSameWindow
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII34ReciprocalAimDoesNotProvideStrictJoyPair
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII35JointPresenceNoSecondHatred

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV20IV21OneCapacityOrderAndDesire
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV23IV24DistinctPracticalOrigins

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV25IV26ExternalMeansAndSameReasonedEffort
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV27KnownObstructionDoesNotEraseAllUnderstanding
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV28DependenceWithoutGoodOfGodTaggedIdea

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV29HumanLevelAgreementInterfaceObstructed
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV30CommonFeatureWithoutInternalHarm
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV32SamePersonPassiveNotSameGround

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII36RecursWithPracticalAimNotRestoration
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII37SameGriefAnchorEitherStrictOrSaturated
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII38SameCauseAllowsDifferentCombinationLaws
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII39RankedWithholdingNotActualAction
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII40CannotInferOtherAsRemainingCause

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII41FavorAscribedToItsDepictedSubject
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII42ExpectedResponseNotRecipientOrGift
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII43TwoDistinctSadnessTokensUnavailable
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII44NoOrderedHateToLoveTransition

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII45CopiedSadnessDoesNotIdentifyRival
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII46LabelTransfersAttributionNotCause
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII47TwoDirectionsDistinctNotProofOfImitation
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII48ReallocationKeepsSameJoy

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII49TwoDescriptionsOneJoy
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII50SameCueNotNecessarilyHope
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII51CarrierHasNoDistinctHumanPair
#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIII52RecallAllowsEqualAttention

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII53SelfKnowledgeNoStrictJoyTokenPair
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII54OwnEffortNotAnImaginedObject
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII55RepresentedDisappointmentNotOwnAct
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII56TwoTargetsShareAResponse
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII57OpposedFeelingsNeedNotHaveDistinctBearers
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII58AdequateActNotExistingJoyOrDesire
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII59CannotIdentifySadnessAndPassiveWitness

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV33PassiveAndSharedFeatureWithoutSecondHuman
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV34OppositionInOneOrientationEpisode
#print axioms EthicaClosed.Audit.CompositeRecall.compositeAgreementOperativeBearerHasFormalExtension
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV35ActualReasonNotHumanAgreement
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV36CommonNotionOfBodyNotJointHighestGood
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV37OwnLivingDesireIsNotSecondBeneficiary
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV38TwoBodilyInputsSameIdea

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV29BodilyEffectSharedWithoutAgreement

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV39ComponentReplacementKeepsItsForm
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV40ExternalMeansIsNotCertifiedCivicBenefit
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV41ValenceScopesKeepOwnBodyAndOccurrence
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV42ActualOperationsPermitNonreversibleRoster
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV43SadnessAndRestraintAreNotIdentified

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV44DesireWithLoveNotAComparison
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV45HatedBodilyCauseNotHumanTarget
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV46PositiveOrientationCoexistsWithSameSadness
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV47FutureImageDoesNotFixDoubtOrGriefTarget
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV48BiasedEsteemAndUnderstandingAtDistinctTargets

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV50AttestedGiftDoesNotIdentifyPity
#print axioms EthicaClosed.Audit.CompositeRecall.compositeNeitherJoyNorGriefIsARealizedIdeaEffect
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV51BorrowedFavorHasNoRealizedIdeaOrigin
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV52ReflectedUnderstandingNotRankedSelfSatisfaction
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV53UnderstandingAndSadnessAreNotTheSameEffect
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV54EarlierAimAndLaterGriefNotOneDeed

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV55SelfEstimateDoesNotEraseSelfRecognition
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV56ExcessiveSelfEstimateCoexistsWithVirtue
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV57PraiseSourceAndContentNeedNotShareValence
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV58PraiseResponseIsNotSameRationalEffect
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV59SameSubjectDifferentActAndPassion
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV60PartOperationAndWholeBodilyGood

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualIV19FavorableAppraisalAndSameAim
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV61ReasonedEffortNotWitnessedAppetitiveTarget
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV62ReasonAboutEssenceNotDatedExistenceProfile
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV63SameSelectionAllowsDifferentGrounds
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV64ActualObstructionAndDifferentIdeaScopes
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV65OrderedOptionsBothPerceived
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV66DatePreservedOrderDoesNotFixMotive

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV31FormalCommonalityDoesNotCertifyGood
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV67LifeAndReasonedEffortNotFearEpisode
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV68AdequateAndInadequateNotBornFreeAntecedent
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV69RestraintComparisonDependsOnActualCoupling
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV70LoveGiftDoesNotPrecludeExpectingThanks
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV71GiftAndReasonNotTwoHumanReciprocity
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV72TruePremiseIsNotSharedFaithfulness
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV73ExternalMeansDoesNotAddASecondAdmissibleCase

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV10ReasonedDerivationDoesNotSeparateBodilyPercepts
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV11RecalledJoyAndAtMostOneRecallTime
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV12AdequateConclusionNotOperationImage
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV16MoreAttributionIsNotDominanceOfDivineLove
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV32IntellectualFulfillmentNotARecordedTemporalJoy
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV33IntellectualLoveWithEternalAspectAtEssenceTag
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV34TemporalRecordBodyEnduresAndIntellectualLove

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV37EternalAspectAndTemporalDisturbanceCoexist
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV38SameAdequateReasonAndTemporalRecall
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV39BodilyRangeDoesNotCountEternalContents
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV40LocatedActiveAndPassiveEffects
#print axioms EthicaClosed.Audit.CompositeRecall.compositeV41SameActWithRetainedPracticalReasons

#print axioms EthicaClosed.Audit.CompositeRecall.compositeBodilyAgreementRepairHasBothEvaluationBranches
#print axioms EthicaClosed.Audit.CompositeRecall.compositeJointFivePartBackbone
#print axioms EthicaClosed.Audit.CompositeRecall.compositeUnrepairedBoundaryInterfacesUninhabited

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV17CausalScopeAndDifferentTruthBearers

#print axioms EthicaClosed.Audit.CompositeRecall.dualConstitutionVocabularyCore
#print axioms EthicaClosed.Audit.CompositeRecall.dualConstitutionSeparatesBothActualMindsAndBodies
#print axioms EthicaClosed.Audit.CompositeRecall.dualConstitutionNeedsNewOccurrenceInterface

#print axioms EthicaClosed.Audit.CompositeRecall.dualCausalOccurrenceBridges
#print axioms EthicaClosed.Audit.CompositeRecall.dualOccurrenceBothMindsReceiveOwnCausalImages

#print axioms EthicaClosed.Audit.CompositeRecall.dualCausalOccurrenceCore
#print axioms EthicaClosed.Audit.CompositeRecall.dualCausalMindBodyBridges

#print axioms EthicaClosed.Audit.CompositeRecall.dualCausalFiniteIdeaBridges
#print axioms EthicaClosed.Audit.CompositeRecall.dualCausalInitialBridges
#print axioms EthicaClosed.Audit.CompositeRecall.dualCausalHumanOrigin
#print axioms EthicaClosed.Audit.CompositeRecall.dualCausalConstitution
#print axioms EthicaClosed.Audit.CompositeRecall.dualCausalMindPart
#print axioms EthicaClosed.Audit.CompositeRecall.dualII13ForEachActualHuman
#print axioms EthicaClosed.Audit.CompositeRecall.dualII13ReturnsDifferentBodies

#print axioms EthicaClosed.Audit.CompositeRecall.dualII13NoSameDirectNondivineStimulus
#print axioms EthicaClosed.Audit.CompositeRecall.dualIII51SharedDistalStimulusAtCommonOperation
#print axioms EthicaClosed.Audit.CompositeRecall.dualIII51ContrastIsNotDeterminedByTheCausalPath

#print axioms EthicaClosed.Audit.CompositeRecall.dualDivineAccessPreservesBodilyPerception
#print axioms EthicaClosed.Audit.CompositeRecall.dualDivineMindBodyBridges
#print axioms EthicaClosed.Audit.CompositeRecall.dualDivineMindPart
#print axioms EthicaClosed.Audit.CompositeRecall.dualDivineCoreStillGivesUniqueBodilyObject
#print axioms EthicaClosed.Audit.CompositeRecall.dualIV36SameDivineReferentDistinctAdequateAspects
#print axioms EthicaClosed.Audit.CompositeRecall.dualExistenceIdeaUniquenessIsAnEncodingChoice

#print axioms EthicaClosed.Audit.CompositeRecall.dualDivineCore

#print axioms EthicaClosed.Audit.CompositeRecall.dualIV36SharedGreatestCognitiveGood
#print axioms EthicaClosed.Audit.CompositeRecall.dualIV36JointWarrantDoesNotEqualizeCognitiveBreadth

#print axioms EthicaClosed.Audit.CompositeRecall.dualIV37ConcernDoesNotRequireRecipientActingFromReason
#print axioms EthicaClosed.Audit.CompositeRecall.dualIV37KnowledgeAndEnjoymentOrdersStaySeparate

#print axioms EthicaClosed.Audit.CompositeRecall.dualIV35FiniteThoughtProductOnSharedCognitiveProfile
#print axioms EthicaClosed.Audit.CompositeRecall.dualIV35ThoughtProductCannotServeAsDirectBodilyOperationSource
#print axioms EthicaClosed.Audit.CompositeRecall.dualIV35NoBodilyEvaluationWitnessForThisProduct
#print axioms EthicaClosed.Audit.CompositeRecall.dualIV35BothTypedWarrantsAreInhabitedWithoutIdentification

#print axioms EthicaClosed.Audit.CompositeRecall.dualConatusLaws
#print axioms EthicaClosed.Audit.CompositeRecall.dualIII01FirstActionAndPassionWithSecondAction

#print axioms EthicaClosed.Audit.CompositeRecall.dualRetainsII40AndSharedIII07

#print axioms EthicaClosed.Audit.CompositeRecall.dualPracticalLaws
#print axioms EthicaClosed.Audit.CompositeRecall.dualIIIIVExactOriginAndUtilityBasis
#print axioms EthicaClosed.Audit.CompositeRecall.dualIV29BothBranchEvaluationsOnTheSameAgency

#print axioms EthicaClosed.Audit.CompositeRecall.dualV23NecessityOfEachBodilyEssenceWithoutTokenIdentity
#print axioms EthicaClosed.Audit.CompositeRecall.dualFivePartBackboneWithExactPracticalActs

#print axioms EthicaClosed.Audit.CompositeRecall.dualV31ExactSeedOnSharedFivePartStructure
#print axioms EthicaClosed.Audit.CompositeRecall.dualV23DoesNotAlreadyGiveSecondPersonsIntuitiveSeed
#print axioms EthicaClosed.Audit.CompositeRecall.dualV36SameActAndVirtueWithDistinctLoveTokens

#print axioms EthicaClosed.Audit.CompositeRecall.dualWholeCauseOfDivineContributions
#print axioms EthicaClosed.Audit.CompositeRecall.dualV17DivineImpassivityOnTheSameActAndLoveModel

#print axioms EthicaClosed.Audit.CompositeRecall.dualII15Body112HasUniqueFiniteConstitutiveSource
#print axioms EthicaClosed.Audit.CompositeRecall.dualII15TwoFiniteConstitutivePartsBlocked

#print axioms EthicaClosed.Audit.CompositeRecall.dualStructuralContainment
#print axioms EthicaClosed.Audit.CompositeRecall.dualII15TwoRegisteredPartsWithoutAddedDirectCauses
#print axioms EthicaClosed.Audit.CompositeRecall.dualIII03SecondActualOriginWithIndependentComposition

#print axioms EthicaClosed.Audit.CompositeRecall.dualEssencePerceptionNoninterference
#print axioms EthicaClosed.Audit.CompositeRecall.dualOwnEssenceAccessIffGuard
#print axioms EthicaClosed.Audit.CompositeRecall.dualEssenceMindPart
#print axioms EthicaClosed.Audit.CompositeRecall.dualEssenceMindBody
#print axioms EthicaClosed.Audit.CompositeRecall.dualEssenceConatusLaws
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedOwnEssenceWithSameActualOperation
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedPracticalLaws
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedV30AndIV24SameSecondActor
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedV31NoSecondStepInRetainedDerivation
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedBodilyRecognitionDoesNotSupplySelf
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedV31RetainsFirstDerivation
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedV36SameActAndVirtueWithDistinctLoveTokens
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedV17DivineImpassivityOnTheSameActAndLoveModel
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedKnowledgeDoesNotEntailSecondLimitedLove
#print axioms EthicaClosed.Audit.CompositeRecall.jointAffectionRequiresOwnOperativeCause
#print axioms EthicaClosed.Audit.CompositeRecall.dualSecondBodyCannotCauseItsOwnOperation
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedII45ForEachActualPrimaryIdea
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedLegacyII47ContextImpossible
#print axioms EthicaClosed.Audit.CompositeRecall.dualScopedDivineFeatures
#print axioms EthicaClosed.Audit.CompositeRecall.dualScopedII47ForBothActualMinds
#print axioms EthicaClosed.Audit.CompositeRecall.dualSecondScopedII16NoSelfProduction
#print axioms EthicaClosed.Audit.CompositeRecall.dualScopedExtensionSeed
#print axioms EthicaClosed.Audit.CompositeRecall.dualSecondV31AttributeSeedUsesSeparateEpisode
#print axioms EthicaClosed.Audit.CompositeRecall.dualRegisteredIdeaModeNever111
#print axioms EthicaClosed.Audit.CompositeRecall.dualSecondFormalModesNotAdequatelyCaused
#print axioms EthicaClosed.Audit.CompositeRecall.dualSecondSeedAndActDoNotSupplyFormalModeCause
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedCommonIdeaTwoDistinctActs
#print axioms EthicaClosed.Audit.CompositeRecall.dualIV35ThoughtProductNotCounterpartPredecessor
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV37SharedReasonStillNeedsActualPlan
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedHighestGoodAccess
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV36SharedCognitiveMaximumOnSameScope
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV36CognitiveMaximumNotTokenUnique
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV36SameMaximumDespiteDifferentAvailableIdeas

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedLegacyAgreementImpossible
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV29BothBodilyBranches
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedSecondBodyEssenceIsANewAccessIffGuard
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedCommonPlanAndDistinctAccessGain
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedRegulation
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedNoAdequateRetroactiveOriginOfPassion
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedV03WithAndWithoutRegulationOnSameEffects
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedAffectOrder
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedAttribution
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedV01FormalEdgeButNotTwoContemplatedIdeas
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedTemporalMind
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedV21DifferentDurationsAcrossTheSameTwoMinds
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedV23EternalEssenceDoesNotGiveLateRecollection

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIII18TwoExactEpisodes

#print axioms EthicaClosed.Audit.CompositeRecall.compositeTarget108IV12cFromAssociatedFuture

#print axioms EthicaClosed.Audit.CompositeRecall.compositeTarget108IV13UsesSameComparison

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV16IV17AppraisedTarget108ButNoEvaluationDesire
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV17SameImageRankingDoesNotGiveTwoActualDesires

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV16PresentDesireSettingForCompared108
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV15EvaluationBridgeCannotAgreeWithActualDesire

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV15RegisteredAvoidanceKeepsActualAgency

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV19AppraisedHarmAndAvoidanceAreSeparate

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV15IV19SameAimDoesNotFixActSpecificConsciousDesire

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV15OneStrongRivalNeedsSourceOppositionAndIntervention

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV16IV17LowerThresholdSameRival

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV18NoJoyWithRegisteredEfficientSource
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV18AlternativeJoyAndSadnessShareBasis

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV20ToIV22cBothActualActors

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV24PracticalProxyDoesNotSupplyIdeaOrigin

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV26SharesActualPremiseNotEveryVirtuousEffect

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV27KeepsDerivedIdeaAndExactTarget

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV28DependenceAndAccessDoNotFixOrdering

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV28DivineKnowledgeFieldFalse
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV28HighestCognitionContextImpossible

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV28ScopedGreatestIdeaTwoVirtuousEffects

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedSharedUsefulnessIndexedContextImpossible
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV29BodyOperationSourceNeedNotBePredecessor

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV30ObstructionAndDestructionHaveDifferentBearers

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV31SameOperationDoesNotTransferSourceGood

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV31cGoodSelectsButDoesNotReplaceOperation

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV32PassiveEffectDoesNotEraseCommonReason
#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedPassiveAgreementIndexedContextImpossible

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV33TwoPassionsWithoutTwoLinkedOrigins

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV33NoSecondLocatedPassiveEpisode

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV34SharedStimulusAndPassionsWithoutPairedDestruction

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV35SharedReasonAndActualProductWithoutCounterpartGood

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV36ExactSharedGreatestTokens

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV37SameGreatestIdeasDifferentPlans

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV38StrictInputGainWithoutNewIdeaOrCertifiedBenefit

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV39ReplacementWithRetainedFormWithoutStrictGain

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV40ScopedMemberBenefitAndObstruction

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV41ActualSadnessDoesNotFixPracticalEvaluation

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV42MixedActualOperationRostersAreIncomparable

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV43LowerPressureWithoutNamedInputRecovery

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV44OpposedOrientationsWithoutCompetingDesire

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV45StipulatedAimDoesNotSupplyDirectOperation

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV46StipulatedReplyDoesNotSupplyAlignedRelief

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV47UnresolvedJoyWithoutSameTargetSadness

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV48PraiseProxyNotSameObjectMismatch

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV49SameJoyAndAcceptanceAtEitherThreshold

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV50NamedConcernDoesNotEntailNewAccess

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV51ExactFavorDoesNotIdentifyReasonOrigin

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV52SoleJoyIsNotAnIdeaEffect

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV53IV54ExactActsAndSadnessStayDistinct

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV55IV56EvaluationThresholdDoesNotEraseVirtue

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV57IV58PraiseContentDoesNotNameReasonedDeed

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV59SharedRepresentationDoesNotIdentifyOperation
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV60LocalScopeCanOmitSecondProperPart

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV62EqualGenuineMarksDoNotIdentifyIdeas

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV63IV64BadAwarenessDoesNotEraseOtherAgency

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV65IV66SameOptionsDoNotFixDateOrder

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV67IV68RationalDeedWithFiniteExposure

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV69EqualForceKeepsSameSignsAcrossCoupling
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV70ExpectedThanksDoesNotIdentifyHumanRecipient

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV71IV72TwoRationalActsDoNotRecordReciprocalGift

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV73WiderOperationRosterIsNotNewAdmissibleCase

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV02FixedAttributionAndJoyUnderAttentionSwitch

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV03V04SharedAspectDoesNotReplacePassiveOrigin

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV05V06ComparedJoyDoesNotCertifyCompleteCausalKnowledge

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV07V08AbsentOperativeContributorNeedNotCauseJoy

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV09V10WiderAttentionDoesNotAddJoyCause

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV11V12ActualRecallAndAdequacyRemainDistinct

#print axioms EthicaClosed.Audit.CompositeRecall.compositeActualV13NoDuplicateDate

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV15JoyAndRecognitionWithoutDivineDirectedEpisode

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV17V18DivineSubjectAndFiniteSadnessStayDistinct

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV19V20OrdinaryLoveAndV36IntellectualRelationDistinct

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV21V22EnduringBodyAndEssenceHaveDifferentScopes

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV23V24SameEssentialSeedNotTargetsExpression

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV25V26SameEndEffortAndConstructiveReadiness

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV27V28SameIntuitiveConclusionReflected

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV29V30WithDistinctSelfAndOwnBodyIdeas

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV31V32AdequateIntuitionAndDatedJoyStayDistinct

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV33V34EternalLoveAndDatedSadnessNotSameClassification

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV35V36FixedGodAndDistinctIntellectualIdeas

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV37V38EternalAspectDoesNotFixTemporalRecall

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV39V40SameMindBodilyScopeAndDistinctClassifiedEffects

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV41V42SameActKeepsReasonWithoutForcedRestraint

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedIV28BothGoodReadingsFailButIntrinsicEffortHolds

#print axioms EthicaClosed.Audit.CompositeRecall.dualGuardedV25ThirdKindEffortDoesNotIdentifyRankedIdeaAndSeed

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII49D2AgreementDoesNotSupplyI04Agreement

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII48WithoutII49Bridges

#print axioms EthicaClosed.Audit.CompositeRecall.compositeI07II10DistinctExistenceCoordinates
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII10SeparateIntrinsicCaseTest

#print axioms EthicaClosed.Audit.CompositeRecall.compositeI24IIA1ProductionAndIntrinsicAbsence
#print axioms EthicaPartI.Audit.i24GapEvenWhenI06cI07I11I14I15
#print axioms EthicaPartI.Audit.i24ModeNecessaryInCasesButNotSelfCaused
#print axioms EthicaPartI.Audit.i24EquivalentToProducedClassification

#print axioms EthicaClosed.Audit.CompositeRecall.compositeI24cI25SameObjectDistinctTargets
#print axioms EthicaPartI.Audit.i25GapEvenWithConservationAndNaturalConsequence
#print axioms EthicaPartI.Audit.i24cI25SeparateTargetsInPairedModels
#print axioms EthicaPartI.Audit.i25TwoBridgesAgreeAtSharedPair

#print axioms EthicaClosed.Audit.CompositeRecall.compositeI27ActualDeterminerIsOperative
#print axioms EthicaPartI.Audit.i27HoldsWithDifferentOperativeAgent
#print axioms EthicaPartI.Audit.i27EquivalentToSomeCauseAtAttempt
#print axioms EthicaPartI.Audit.i29OperationInvariantWhenBothCasesAttempt

#print axioms EthicaPure.Audit.i29AndI33FailEvenWithI26I27OneActualAttempt
#print axioms EthicaPure.Audit.i29AndI33HoldWhileFixedTargetsCauseChanges
#print axioms EthicaPure.Audit.i29OperationIffCauseTransport

#print axioms EthicaClosed.Audit.CompositeRecall.compositeI33EqualOrderAtActualPair
#print axioms EthicaPartI.Audit.i33DifferentLabelsWithUniqueGodAndSameEffects
#print axioms EthicaPartI.Audit.i33B100AtPairIffSameOrder
#print axioms EthicaPartI.Audit.i33UnderI29IffAllOrdersSame

#print axioms EthicaPartI.Audit.i18CanHoldWithoutB57Coverage
#print axioms EthicaClosed.Audit.CompositeRecall.compositeI18AndIntellectScopeDoNotForceII03Candidate
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII03II04ActualModeInComprehensiveContent

#print axioms EthicaClosed.Audit.CompositeRecall.featureTwoComprehensiveCandidatesOriginalExistenceBridge
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII04FixedContentAllowsTwoActualCandidates
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII04IdentityBridgeFailsDespiteContentLaws

#print axioms EthicaClosed.CandidateNeutralIdeaLaws.II05ForActualIdea
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII05TwoCandidatesSameThoughtRole

#print axioms EthicaClosed.ThroughII.II07LiftAlongTagSection
#print axioms EthicaClosed.ThroughII.II07ProjectTypedIdeaPath
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII07CoherentPathNotFormalPredecessorPath

#print axioms EthicaClosed.ThroughII.II09ProjectAlignedFormalPath
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII09FormalPredecessorNotII07Edge
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII09AlignedStepProjectsToActualBodyEdge

#print axioms EthicaClosed.ThroughIIConstitution.II13PrimaryBodyNecessaryYetNotStable
#print axioms EthicaClosed.ThroughIIConstitution.II11DeterminationIfFiniteKind
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII11II13BodyNecessityDoesNotSetHumanIntrinsicExistence

#print axioms EthicaClosed.Audit.CompositeRecall.narrowedPrimaryCore
#print axioms EthicaClosed.Audit.CompositeRecall.narrowedPrimaryPartIICore
#print axioms EthicaClosed.Audit.CompositeRecall.narrowedPrimaryPreservesSourceConsequences
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII11AttributeRouteNeedsMoreThanCore

#print axioms EthicaClosed.Audit.CompositeRecall.unqualifiedBodyOccurrenceCore
#print axioms EthicaClosed.Audit.CompositeRecall.unqualifiedBodyOccurrenceII11AndII11c
#print axioms EthicaClosed.Audit.CompositeRecall.unqualifiedBodyOccurrenceII09c
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII12SameObjectCausalityDoesNotGivePerception

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII13DirectUniquenessViaFixedPrimary
#print axioms EthicaClosed.Audit.CompositeRecall.twoDirectBodiesCore
#print axioms EthicaClosed.Audit.CompositeRecall.twoDirectBodiesII12Witness
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII13ExtraDirectBodyNeedsPrimaryLink

#print axioms EthicaClosed.Audit.CompositeRecall.withoutHumanCompositionCore
#print axioms EthicaClosed.Audit.CompositeRecall.withoutHumanCompositionII13
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII13cSensedPairDoesNotGiveIndependentComposition

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII15OrderedDistinctIdeasBeforePartRelation
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII15All108InputsBeforeMereology
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII15OrderedFamilyWithOnlyOneProperPart

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII16c1TwoActualContributorsWithoutGlobalDiversity
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII16c1ActualOperationsDoNotIndexDistinctPercepts

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII16c2ExactJointEpisodeFiberForIdea8
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII16c2OwnCoordinateIdentifiedNotDirectlyKnown

#print axioms EthicaClosed.Audit.CompositeRecall.markedBlockingSatisfiesII17Bridges
#print axioms EthicaClosed.Audit.CompositeRecall.excludingBlockingSatisfiesII17Bridges
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII17SameBlockMarkDifferentCessation
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII17TraceAndAbsenceUnchangedAtBlock

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII18PresentationAloneDoesNotIdentifyRecallStage
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII18SameLaterPerceptDoesNotReverseRecall

#print axioms EthicaClosed.Audit.CompositeRecall.primaryIdeaAlsoPerceivedCore
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII19RenewalAndQualificationCanCoexist
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII19ExactRenewalExclusionFailsForLinked108
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII19MediatedObservationSurvivesPrimaryPerception

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII20ExactReflectiveFormalCause
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII20RepresentedModeIsNotImmediateReflectiveCause
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII20SameAttributeButDistinctFiniteCauses

#print axioms EthicaClosed.Audit.CompositeRecall.bodilyOnlyUnionSupportsFirst
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII21BodilyFirstUnionNeedNotExtendToReflection
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII21TagActualUnionNeedsNoTransferFromFirst

#print axioms EthicaClosed.Audit.CompositeRecall.withoutMetaPerceptCore
#print axioms EthicaClosed.Audit.CompositeRecall.withoutMetaPerceptReflection
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII22FormalReflectionStillExistsWithoutMetaPercept
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII22SameSubjectScopeNeedsBridge
#print axioms EthicaClosed.Audit.CompositeRecall.withoutMetaPerceptHasActualReflectionForEveryPercept

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII23BothActualOperationsHaveReflectedSelfWitness
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII23SamePairForEitherOperation
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII23NoOperationDecoderFromPerceptAndReflection

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII24SelectiveRepairOfPartHistory
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII24BodyReplacementSurvivesSelectiveHistoryRepair
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII24NoMissing108CauseAfterSelectiveRepair
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII24ActualPartPredecessorAndRepairCoexist

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII25SamePerceptOneExternalExplanationRepaired
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII25NoMissing120CauseAfterSelectiveRepair
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII25ExternalCauseUnchangedInSelectiveRepair

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII26ExactSourceForAbsent120

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII26DatedOperationHasNoWholeExistenceCause

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII26cSameHistoricalPerceptBeforeAndAfterAccessRepair

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII27SamePerceptOwnExplanationRepairedNotDirect

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII27FormalPredecessorDoesNotForceExplanatoryGap

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII28DistinctPartStillLacksPremiseAfterOwnAndExternalRepair

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII29FixedPerceptAndReflectionSelectiveAccess

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII29SameTrueReflectionNeedsAccessTransfer

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII29cIsolationFlagNotNeededForFixedEncounter
#print axioms EthicaClosed.ThroughIIConstitution.II29cWithoutIsolationFlag

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII30OrdinaryBodyExplanationDoesNotDecideDuration

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII30ActualChainReaches112WithoutFixingEndpoint

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII31OrdinaryExternalExplanationLeaves124Missing

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII31cMissingDurationAndSameOrderInvarianceCoexist

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII31cTemporalAbsenceDoesNotRequireDifferentOrder

#print axioms EthicaClosed.Audit.CompositeRecall.featureSameAgreementWithoutTruth8Core

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII32SameAgreementAndCauseDifferentTruth

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII32ComparatorRetainsExactCausalMatch

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII33FalsePresentationCandidateFailsOnlyDisagreement

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII33RemovingTruthLabelDoesNotMakePositiveMismatch

#print axioms EthicaClosed.Audit.CompositeRecall.completeScopeWithoutCommonSeedAgreement

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII34ActualAdequateSeedNeedsAdmissionToRestrictedScope

#print axioms EthicaClosed.Audit.CompositeRecall.completeScopeWithoutCommonSeedStillConvertsAgreement

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII35SameFalsePresentationWithPerceivedCorrection

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII35FalsityPartitionNeedsPerceivedCorrectionExclusion

#print axioms EthicaClosed.Audit.CompositeRecall.markedFalsePresentationStillUsesGodScope

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII36SameCausalModesWithConflictingCompleteJudgmentMark

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII36CausalInvarianceDoesNotExcludeMarkedFalsity

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII37EvenDistinctSharedCoordinateCanBeIntrinsicallyInseparable

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII38SameSharedFeatureDoesNotGiveEveryReadoutItsMarks

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII38ExactMarkTransferFailsIfAffectionIsNewReadout

#print axioms EthicaClosed.ThroughIIConstitution.II38cWithoutReadoutTransfer

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII39LocalFamilyRetainsTheSharedPartWholeFeature
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII39LocalProjectionSurvivesSelectiveExternalExplanationRepair

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII39cTwoAdequateIdeasButNoSecondOperativeFeature

#print axioms EthicaClosed.Audit.CompositeRecall.ii40WithoutOutputMarksPreservesCore
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII40ActualScopedDerivationDoesNotDetermineOutputMarks
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII40ExactMarkPreservationFailsInComparingVocabulary

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII41RationalRouteNeedsAdequacyAdmission
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII41ExactAdequacyBridgeFailsDespiteTruthInComparingVocabulary

#print axioms EthicaClosed.Audit.CompositeRecall.ii42AlsoSignRouteAdmitsAllKnowledgeKindBridges
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII42CoexistingSignRouteDoesNotCancelIndependentDiscrimination

#print axioms EthicaClosed.Audit.CompositeRecall.ii43RationalReflectionWithoutAccessCore
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII43TrueAdequateReflectionNeedNotBeAccessibleToSameMind

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII44SameExistenceBridgeDoesNotFixTheEssenceCase

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII44c1DelayedPresentationIsNotItsExistenceTarget

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII44c1ScholiumJointPresenceDoesNotSupplyTwoRecallDates

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII44c2SameSeedDoesNotDischargeCommonNonessentiality

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII45QualifiedCauseAloneDoesNotDeterminePrimaryAttributeContent
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII45ExactAttributeBridgeFailsInRestrictedConceptReading

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII46WholeAndPartInvolvementDoesNotGiveOneSharedFeature
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII46ExactPartWholeBridgeFailsInRestrictedCommonVocabulary

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII47ActualAffectionPerceptSuppliesItsOwnII45Input

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII48SameFormalDeterminerDoesNotSelectOneOperation

#print axioms EthicaClosed.Audit.CompositeRecall.ii49RestrictedConstitutiveJudgmentIsUnique
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII49ScopedConstitutiveJudgmentDoesNotTransferThroughD2

#print axioms EthicaClosed.Audit.CompositeRecall.ii49cScopedModeCollectionsAgree
#print axioms EthicaClosed.Audit.CompositeRecall.compositeII49cUnperceivedPrimaryModeIsOutsideScopedEquality

#print axioms EthicaClosed.Audit.CompositeRecall.compositeII49ScholiumCorrectiveAccessDoesNotFixTheResponse

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII01SameActionAdmitsTwoAdequateConceptualOrigins

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII02DirectOwnBodyIsNotCrossAttributeDetermination

#print axioms EthicaClosed.Audit.CompositeRecall.iii03AgreementOnSameEffectAmongActualOrigins
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII03TwoAdequateOriginsButNoFragmentaryOriginForSameAct

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII04ExternalDestructionIsWithinOneAttribute

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV31D1DoesNotExcludeUncertifiedPreservation

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII05TwoPartsAndDestructionDoNotDestroyWhole

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII06OppositionDoesNotPreventActualLaterAbsence
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII08SameUnlimitedEndRuleDifferentActualSurvival

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII07PairedMindBodyDoNotShareEffectProfile

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII09EffortAwarenessDoesNotFixExternalOrigin

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII10CoreWithPerceivedExternalDestroyer

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII10ActualDestroyerCanBePerceivedWithoutCooccurrence

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII12III13BlockingAndSeekingAreSeparate

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII14LearnedPairDoesNotMakeAffectRecallSymmetric

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII15To17OneObjectHasTwoCauseRoles

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII15AccidentalJoyDoesNotSupplyDesireForItsCue

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII18SameFutureImageJoyWithHopeOrSecurity

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII18OneUnresolvedViewMaySupportHopeAndFear


#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII20DestructionRouteDoesNotFixReversePreservation

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII23PreservationOppositionIsAnExtraBridge

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII22III24AttributionWithoutActualOtherAffect

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII25III26BothEffortsWithoutActualContent

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII27CorollaryChangesPriorNeutralityAtNextStage


#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII28EffortSurvivesWhenPracticalAvailabilityDoesNot

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII30SelfAttributionDoesNotSupplyEfficientSource

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII29III30ReviewedProjectIsNotThePerformedDeed


#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII31AddedAttributionCanUseOneJoy

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII32RemovalNeedsTheOutcomeLink


#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII34TwoOrderedAidsStillNeedStrictJoyTransfer

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII35RivalBondBridgeCannotBeAddedUnchanged


#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII36cRememberedJoyAndGriefWithExplicitLoss

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII37NonStrictFirstLinkCannotBeCuredByStrictEffort


#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII38MaximumStrictExactlyAboveSharedAnchor

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII38SameCauseHasExactMaximumThreshold

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII40ThirdSourceRemainsAfterSelfCreditIsExcluded


#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII42DisappointmentDoesNotAttributeGriefToRecipient

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII43CountereffortEndsInfluenceOnlyInRegisteredConflict


#print axioms EthicaClosed.Audit.CompositeRecall.iii44CueIsNotSadness

#print axioms EthicaClosed.Audit.CompositeRecall.iii44ExperiencedAtCue

#print axioms EthicaClosed.Audit.CompositeRecall.iii44ActualEarlierHatred

#print axioms EthicaClosed.Audit.CompositeRecall.iii44ActualLaterJoy

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII44IIIIV46ReplacedStanceRequiresCessation


#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII45DepictedRivalTransfersSadnessWithoutEfficientCause


#print axioms EthicaClosed.Audit.CompositeRecall.iii46OnlyOriginalCueCanBeExperienced

#print axioms EthicaClosed.Audit.CompositeRecall.iii46AddedMemberNotPresented

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII46MembershipWithoutAnImageDoesNotExtendOrientation


#print axioms EthicaClosed.Audit.CompositeRecall.iii47EarlierNeutralityForTarget120

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII47EarlierNeutralityGivesDistinctImitatedGrief


#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII48DetachmentKeepsSadnessAndOtherAttribution

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII50DatedDoubtIsNotInstability


#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII52SwitchRecordStillNeedsShorteningRule

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII55RecordedBlockCanBeUsedThroughIII54
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII55KeepOwnEffortAndSadnessWithoutBlock
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII55ImageNotEnoughForSpecificBlockedEffort

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII56NoKindRecoveryFromUnmarkedPercept
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII56SourceRetainingCorrespondenceCannotFactorThroughSharedIdea

#print axioms EthicaClosed.Audit.CompositeRecall.compositeFromSelf3EffectTargets
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII59ExcludesActiveSadnessWithoutPassiveBridge
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII59ConclusionDoesNotSupplyV34PassionAtThisSadness
#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII58ActualAdequateReflectionStillNeedsAffectLink

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV53IV54NegativeEthicalClaimsNeedNotInferPassion

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIV63RegisteredFearNotThisRationalMotive

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV18SameOriginExcludesOnlyThatSadnessWithoutPassiveBridge

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV18GeneralAcquaintanceDoesNotAdequatelyExplainThisAttribution

#print axioms EthicaClosed.Audit.CompositeRecall.dualV20SharedGoodAndConcernDoNotSupplyThisJointContribution

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV08ActualContributorCanEnterThePositiveComparison

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV08SameContributorNeedsPositiveWeightInTheComparison

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV20SameObjectDepictionSuppliesAdditionalSupportOnly

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV20NoEnvyInThisJoyDoesNotExcludeTheOtherSadResponse

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII33ReciprocalAimDoesNotEntailActualReturn

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII28OppositeAimsCanCoexistAtOneTarget

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV15AdequateAspectsDoNotGiveTwoStrictlyOrderedJoys

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV15RealizedAdequateEffectStillNeedsJoyAndCauseReports

#print axioms EthicaClosed.Audit.CompositeRecall.compositeIII53MediatedSelfActCanBeExperiencedWithoutItsJoy

#print axioms EthicaClosed.Audit.CompositeRecall.compositeV15OneReflectedTokenCannotRankBothOperations
