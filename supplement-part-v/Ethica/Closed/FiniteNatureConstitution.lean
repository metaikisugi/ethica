import Ethica.Closed.FiniteNatureWidening
import Ethica.Closed.ConstitutivePerception

namespace EthicaPartII
open Vocabulary
def Vocabulary.withMoreFiniteNature {M : EthicaPartI} (N : Vocabulary M) (R : M.Thing → M.Thing → Prop) :
    Vocabulary (M.withMoreFiniteNature R) :=
  { IntrinsicCase := N.IntrinsicCase
    intrinsicCaseAdmissible := N.intrinsicCaseAdmissible
    intrinsicExists := N.intrinsicExists
    intrinsicConceptAvailable := N.intrinsicConceptAvailable
    extendsAttribute := N.extendsAttribute
    human := N.human
    mind := N.mind
    thinks := N.thinks
    formsConcept := N.formsConcept
    conceptFollowsThinking := N.conceptFollowsThinking
    mindActsInConcept := N.mindActsInConcept
    seeminglyReceivesFromIdeatum := N.seeminglyReceivesFromIdeatum
    genuineIntrinsicIdeaMark := N.genuineIntrinsicIdeaMark
    hasIntrinsicIdeaMark := N.hasIntrinsicIdeaMark
    timeNoLater := N.timeNoLater
    intrinsicNatureFixesDurationEnd := N.intrinsicNatureFixesDurationEnd
    causesExistenceAlsoFixesDurationEnd := N.causesExistenceAlsoFixesDurationEnd
    morePerfection := N.morePerfection
    jointlyProduces := N.jointlyProduces
    nonIdeaThoughtOf := N.nonIdeaThoughtOf
    affectionOfMind := N.affectionOfMind
    affectIdeatum := N.affectIdeatum
    ideaHeldBy := N.ideaHeldBy
    sensedAffection := N.sensedAffection
    sensesOrPerceives := N.sensesOrPerceives
    particularThought := N.particularThought
    particularExtension := N.particularExtension
    ideaMode := N.ideaMode
    comprehensiveIdeaOf := N.comprehensiveIdeaOf
    comprehensiveContent := N.comprehensiveContent
    conceptInvolvesAttribute := N.conceptInvolvesAttribute
    formalEssenceInAttribute := N.formalEssenceInAttribute
    objectiveIncludedIn := N.objectiveIncludedIn
    ideaRepresentsTemporalExistence := N.ideaRepresentsTemporalExistence
    ideaConnection := N.ideaConnection
    objectOccurrence := N.objectOccurrence
    occurrenceRepresentedBy := N.occurrenceRepresentedBy
    primaryIdeaFor := N.primaryIdeaFor
    partOfInfiniteIntellect := N.partOfInfiniteIntellect
    divineIdeaQuaMind := N.divineIdeaQuaMind
    perceivesOccurrenceIdea := N.perceivesOccurrenceIdea
    directMindObject := N.directMindObject
    humanComposedOf := N.humanComposedOf
    formalCauseAsAttribute := N.formalCauseAsAttribute }
theorem Vocabulary.coreWithMoreFiniteNature {M : EthicaPartI} (N : Vocabulary M) (R : M.Thing → M.Thing → Prop)
    (C : N.CoreLaws) : (N.withMoreFiniteNature R).CoreLaws := by
  constructor
  · simpa only [D2Text,EssentialBySetting,EssentialByDoubleDependence,withMoreFiniteNature] using C.d2
  · simpa only [D3GlossText,IdeaOfMind,withMoreFiniteNature] using C.d3
  · simpa only [D5GlossText,Duration,ContinuousExistenceBetween,withMoreFiniteNature] using C.d5
  · simpa only [D6Text,withMoreFiniteNature] using C.d6
  · simpa only [II_A1,A1IntrinsicallyContingent,withMoreFiniteNature] using C.a1
  · simpa only [II_A2,withMoreFiniteNature] using C.a2
  · simpa only [II_A3,withMoreFiniteNature] using C.a3
  · simpa only [II_A4,withMoreFiniteNature] using C.a4
  · simpa only [II_A5,Body,SingularThing,withMoreFiniteNature] using C.a5
def BridgeAxioms.withMoreFiniteNature {M : EthicaPartI} {N : Vocabulary M} (B : BridgeAxioms N)
    (R : M.Thing → M.Thing → Prop) : BridgeAxioms (N.withMoreFiniteNature R) :=
  { b01ThinkingHasAModalWitness := B.b01ThinkingHasAModalWitness
    b01DifferentThoughtsShareAttribute := B.b01DifferentThoughtsShareAttribute
    b02SensedBodyHasAModalWitness := B.b02SensedBodyHasAModalWitness
    b02DifferentExtendedModesShareAttribute := B.b02DifferentExtendedModesShareAttribute
    b03ThoughtAndNatureConsequencesYieldComprehensiveCandidate := B.b03ThoughtAndNatureConsequencesYieldComprehensiveCandidate
    b04ComprehensiveIdeaInActualIntellect := B.b04ComprehensiveIdeaInActualIntellect
    b04ComprehensiveScopeIsFixed := by
      intro g i a god full rel attr bearer y
      apply B.b04ComprehensiveScopeIsFixed g i a god full rel attr _ y
      cases eq : M.ideatum i <;> simpa only [eq,EthicaPartI.TargetBearer] using bearer
    b04SameComprehensiveContentSeparatesIdeaTokens := B.b04SameComprehensiveContentSeparatesIdeaTokens
    b05ActualFormalIdeaIsAParticularThought := B.b05ActualFormalIdeaIsAParticularThought
    b06AssignedAttributeCorrespondsToConcept := B.b06AssignedAttributeCorrespondsToConcept
    b06SelfConceivedAttributeExcludesOtherAttributeFromMode := B.b06SelfConceivedAttributeExcludesOtherAttributeFromMode
    b06AttributedModeHasFormalCauseQuaAttribute := B.b06AttributedModeHasFormalCauseQuaAttribute
    b06AttributedCauseControlsAttributeOfConcept := B.b06AttributedCauseControlsAttributeOfConcept
    b07AlignedKnowledgeYieldsIdeaOrder := B.b07AlignedKnowledgeYieldsIdeaOrder
    b07IdeaOrderReflectsCausation := B.b07IdeaOrderReflectsCausation }
end EthicaPartII

namespace EthicaClosed
open EthicaPartII

def ThroughII.withMoreFiniteNature (F : ThroughII) (R : F.M.Thing → F.M.Thing → Prop) :
    ThroughII where
  I := F.I.withMoreFiniteNature R
  II := ⟨⟨F.N.withMoreFiniteNature R,F.N.coreWithMoreFiniteNature R F.II.val.property⟩,
    F.II.property.withMoreFiniteNature R⟩
  inherence := ⟨F.inherence.selfLocusIsSubstance,F.inherence.otherLocusIsSubstance⟩
  representation := ⟨F.representation.representsActual⟩
  explanation := ⟨F.explanation.explains,F.explanation.mediated,F.explanation.realize⟩

set_option maxHeartbeats 3000000 in
/-- All second-part constitution fields except the disallowed rival
body test merely depend on unchanged vocabulary. The additional
obligation is restricted to new effects of a distinct direct object. -/
def ThroughIIConstitution.withMoreFiniteNature (F : ThroughIIConstitution)
    (R : F.M.Thing → F.M.Thing → Prop)
    (compatible : ∀ h b x y, F.N.human h → F.N.Body b →
      F.N.directMindObject h b → F.N.directMindObject h x → x ≠ b →
      R x y → F.M.EffectFollowsFromNature x y) :
    ThroughIIConstitution where
  toThroughII := F.toThroughII.withMoreFiniteNature R
  humanOrigin :=
    { b10SubstantialNecessitySurvivesIntrinsicRestriction := F.humanOrigin.b10SubstantialNecessitySurvivesIntrinsicRestriction
      b10cActualHumanHasEssenceRepresentative := F.humanOrigin.b10cActualHumanHasEssenceRepresentative }
  constitution :=
    { b11PriorIdeasConstituteActualMind := F.constitution.b11PriorIdeasConstituteActualMind
      b11ActualPrimaryIdeaHasExistenceIdeatum := F.constitution.b11ActualPrimaryIdeaHasExistenceIdeatum
      b11NonsingularActualObjectNeedsAttributeRoute := F.constitution.b11NonsingularActualObjectNeedsAttributeRoute
      b11PrimaryStableInfiniteObjectSupportsIntrinsicHumanExistence := F.constitution.b11PrimaryStableInfiniteObjectSupportsIntrinsicHumanExistence }
  partInIntellect :=
    { b11cPrimaryFiniteIdeaMakesMindPart := F.partInIntellect.b11cPrimaryFiniteIdeaMakesMindPart
      b11cQuaMindSupportsPerception := F.partInIntellect.b11cQuaMindSupportsPerception
      b12SameObjectPredecessorFixesMindQualification := F.partInIntellect.b12SameObjectPredecessorFixesMindQualification }
  finiteIdeas :=
    { b09ActualSingularIdeaHasFiniteFormalMode := F.finiteIdeas.b09ActualSingularIdeaHasFiniteFormalMode
      b09PriorFiniteThoughtStateHasIdeaBearer := F.finiteIdeas.b09PriorFiniteThoughtStateHasIdeaBearer }
  occurrences :=
    { b09cComprehensiveIdeaCoversFormallyOperatingOccurrence := F.occurrences.b09cComprehensiveIdeaCoversFormallyOperatingOccurrence
      b09cOccurrenceHasCausalTarget := F.occurrences.b09cOccurrenceHasCausalTarget
      b09cCausalEdgeAndFormalPredecessorAlign := F.occurrences.b09cCausalEdgeAndFormalPredecessorAlign }
  bodilyComposition :=
    { b13SensedBodySample := F.bodilyComposition.b13SensedBodySample
      b13DifferentPrimaryObjectExcludesQuaMind := F.bodilyComposition.b13DifferentPrimaryObjectExcludesQuaMind
      b13ActualPrimaryTargetIsDirect := F.bodilyComposition.b13ActualPrimaryTargetIsDirect
      b13DirectObjectHasFiniteConstitutiveIdea := F.bodilyComposition.b13DirectObjectHasFiniteConstitutiveIdea
      b13DistinctObjectHasPerceptuallyDisallowedEffect := by
        intro h b x y human body direct rival different effect
        apply F.bodilyComposition.b13DistinctObjectHasPerceptuallyDisallowedEffect
          h b x y human body direct rival different
        rcases effect with infinite | before | new_
        · exact .inl infinite
        · exact .inr before
        · exact compatible h b x y human body direct rival different new_
      b13cPrimaryIdeaAndSensedBodyConstituteHuman := F.bodilyComposition.b13cPrimaryIdeaAndSensedBodyConstituteHuman }

end EthicaClosed
#print axioms EthicaClosed.ThroughIIConstitution.withMoreFiniteNature
