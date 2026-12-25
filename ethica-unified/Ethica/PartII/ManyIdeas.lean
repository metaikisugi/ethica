import Ethica.PartII.II46ToII49
import Ethica.PartII.InitialModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

/-- First refinement of the simultaneous model: every numerical
    bearer has its own existence idea. Operation and attribute
    refinements are separate, deliberately not claimed here. -/
def ideasWithTargets (O I : Type) (target : I → EthicaTarget Nat O) : EthicaPartI := { mixedWithOperation O with
  Idea := I
  advancesKnowledgeOfIntellection _ _ := True
  ideaInIntellect _ _ := True
  ideaUnderAttribute _ _ := True
  isTrueIdea _ := True
  ideatum := target
  agreesWith _ _ := True }

variable {O I : Type} (target : I → EthicaTarget Nat O)
variable (existenceToken : Nat → I)
variable (existenceSpec : ∀ n, target (existenceToken n) = .existence n)

def targetIdeasCore : EthicaPartI.CoreModel :=
  ⟨ideasWithTargets O I target,⟨(mixedCoreAt (O := O)).d1,(mixedCoreAt (O := O)).d2Cross,(mixedCoreAt (O := O)).d3,(mixedCoreAt (O := O)).d5,(mixedCoreAt (O := O)).a1,
    (mixedCoreAt (O := O)).a2,(mixedCoreAt (O := O)).a3,(mixedCoreAt (O := O)).a4,(mixedCoreAt (O := O)).a5,(fun _ _ => trivial),(mixedCoreAt (O := O)).a7⟩⟩

include existenceSpec in
theorem targetIdeasPreI16 : EthicaPartI.BridgesThroughI15 (ideasWithTargets O I target) where
  b01KeepsSameBearer := (mixedPreI16At (O := O)).b01KeepsSameBearer
  b02CommonNeedsOutsideConcept := (mixedPreI16At (O := O)).b02CommonNeedsOutsideConcept
  b03InclusionOnExistenceTarget := (mixedPreI16At (O := O)).b03InclusionOnExistenceTarget
  b04SelfInherenceIsSelfConception := (mixedPreI16At (O := O)).b04SelfInherenceIsSelfConception
  b04OtherInherenceYieldsAConception := (mixedPreI16At (O := O)).b04OtherInherenceYieldsAConception
  b04ProfilesSeparate := (mixedPreI16At (O := O)).b04ProfilesSeparate
  b05SharedAttributeMatchesProfiles := (mixedPreI16At (O := O)).b05SharedAttributeMatchesProfiles
  b05TrueSubstanceIdea := fun x _ _ => ⟨existenceToken x,trivial,existenceSpec x⟩
  b05AffectionContrastRequiresReversePriority := by
    intro x y sx sy contrast _ _ px py
    exact (mixedPreI16At (O := O)).b05AffectionContrastRequiresReversePriority x y sx sy contrast ⟨(),trivial⟩ ⟨(),trivial⟩ px py
  b06ProductionMakesEndpointsActual := (mixedPreI16At (O := O)).b06ProductionMakesEndpointsActual
  b06ProductionIsExistenceCause := (mixedPreI16At (O := O)).b06ProductionIsExistenceCause
  b07ExistenceCauseCoverage := (mixedPreI16At (O := O)).b07ExistenceCauseCoverage
  b07ForeignExistenceCauseIsProduction := (mixedPreI16At (O := O)).b07ForeignExistenceCauseIsProduction
  b06cKnowledgeDependenceOnExistenceTarget := (mixedPreI16At (O := O)).b06cKnowledgeDependenceOnExistenceTarget
  b08SubstantialEssenceIsActual := (mixedPreI16At (O := O)).b08SubstantialEssenceIsActual
  b08SameKindLimiterIsSubstantial := (mixedPreI16At (O := O)).b08SameKindLimiterIsSubstantial
  b08SameKindLimiterSharesAttribute := (mixedPreI16At (O := O)).b08SameKindLimiterSharesAttribute
  b09CardinalComparison := (mixedPreI16At (O := O)).b09CardinalComparison
  b09RealityRespectsAttributeEmbedding := (mixedPreI16At (O := O)).b09RealityRespectsAttributeEmbedding
  b10AttributeDependenceDescends := (mixedPreI16At (O := O)).b10AttributeDependenceDescends
  b11GodCandidate := (mixedPreI16At (O := O)).b11GodCandidate
  b11MissingCaseMakesConceivable := (mixedPreI16At (O := O)).b11MissingCaseMakesConceivable
  b11aNonexistenceHasReason := (mixedPreI16At (O := O)).b11aNonexistenceHasReason
  b11aInternalObstacleExcludesIntrinsicExistence := (mixedPreI16At (O := O)).b11aInternalObstacleExcludesIntrinsicExistence
  b11aExternalBlockerIsSubstantialAndPresent := (mixedPreI16At (O := O)).b11aExternalBlockerIsSubstantialAndPresent
  b11aExternalBlockerSharesFeature := (mixedPreI16At (O := O)).b11aExternalBlockerSharesFeature
  b11bSomethingActuallyExists := (mixedPreI16At (O := O)).b11bSomethingActuallyExists
  b11bSubstantialEssenceAcrossCases := (mixedPreI16At (O := O)).b11bSubstantialEssenceAcrossCases
  b11bLackOfNecessityLowersPower := (mixedPreI16At (O := O)).b11bLackOfNecessityLowersPower
  b11bNonGodCannotOutpowerGod := (mixedPreI16At (O := O)).b11bNonGodCannotOutpowerGod
  b12ConceivedDivisionYieldsSplit := fun _ _ _ _ h => False.elim (h.1)
  b12RetentionUniform := (mixedPreI16At (O := O)).b12RetentionUniform
  b12RetentionYieldsSubstantialPart := (mixedPreI16At (O := O)).b12RetentionYieldsSubstantialPart
  b12RetainingInfSelfCausedPartsConstituted := (mixedPreI16At (O := O)).b12RetainingInfSelfCausedPartsConstituted
  b12IndependentOfPartAllowsSeparation := (mixedPreI16At (O := O)).b12IndependentOfPartAllowsSeparation
  b12DivisionCannotOmitAComponent := (mixedPreI16At (O := O)).b12DivisionCannotOmitAComponent
  b12NonretainingSplitHasEqualRefinement := (mixedPreI16At (O := O)).b12NonretainingSplitHasEqualRefinement
  b12EqualSplitThatLosesNatureDestroysWhole := (mixedPreI16At (O := O)).b12EqualSplitThatLosesNatureDestroysWhole
  b13ActualCaseAdmissible := (mixedPreI16At (O := O)).b13ActualCaseAdmissible
  b13RetainedAbsoluteNatureSharesAnAttribute := (mixedPreI16At (O := O)).b13RetainedAbsoluteNatureSharesAnAttribute
  b13EachDivisibleSubstanceHasTrueDivisionAttribute := fun _ _ _ _ split => False.elim (split.2.2.2.1)
  b13ScholSubstantialProperPartFinite := (mixedPreI16At (O := O)).b13ScholSubstantialProperPartFinite
  b14AnyActualSubstanceHasAffirmativeAttribute := (mixedPreI16At (O := O)).b14AnyActualSubstanceHasAffirmativeAttribute
  b14SubstanceConceptionHasSubstantialBearer := (mixedPreI16At (O := O)).b14SubstanceConceptionHasSubstantialBearer
  b14c2SubstantialBodyOrThoughtRepresentsAnAttribute := (mixedPreI16At (O := O)).b14c2SubstantialBodyOrThoughtRepresentsAnAttribute
  b14c2ModalBodyOrThoughtIsUnderABearerAttribute := (mixedPreI16At (O := O)).b14c2ModalBodyOrThoughtIsUnderABearerAttribute
  bD1CauseCoordinate := (mixedPreI16At (O := O)).bD1CauseCoordinate

include existenceSpec in
theorem targetIdeasBridges [Inhabited O] : EthicaPartI.BridgeAxioms (ideasWithTargets O I target) where
  toBridgesThroughI15 := targetIdeasPreI16 target existenceToken existenceSpec
  b16EachIntelligibleThingFollowsDefinition := (mixedBridgesAt (O := O)).b16EachIntelligibleThingFollowsDefinition
  b16DefinitionsHaveNaturalConsequences := (mixedBridgesAt (O := O)).b16DefinitionsHaveNaturalConsequences
  b16AttributesHaveDistinctIntelligibleConsequences := (mixedBridgesAt (O := O)).b16AttributesHaveDistinctIntelligibleConsequences
  b16c1NecessityIsEfficientProduction := (mixedBridgesAt (O := O)).b16c1NecessityIsEfficientProduction
  b17ExternalDeterminerIsOutsideGod := (mixedBridgesAt (O := O)).b17ExternalDeterminerIsOutsideGod
  b17NaturalConsequencesAndUnforcedAction := (mixedBridgesAt (O := O)).b17NaturalConsequencesAndUnforcedAction
  b17c1AlienIncitementIsExternalDetermination := (mixedBridgesAt (O := O)).b17c1AlienIncitementIsExternalDetermination
  b17c2SubstantialSelfCauseSuffices := (mixedBridgesAt (O := O)).b17c2SubstantialSelfCauseSuffices
  b17c2IntrinsicSufficiencyIsSubstantial := (mixedBridgesAt (O := O)).b17c2IntrinsicSufficiencyIsSubstantial
  b18ActualEffectInIntellectScope := (mixedBridgesAt (O := O)).b18ActualEffectInIntellectScope
  b19SubstantialEssenceEntailsExistenceInDefinition := (mixedBridgesAt (O := O)).b19SubstantialEssenceEntailsExistenceInDefinition
  b19ConstitutiveAttributeInheritsDefinitionalEternity := (mixedBridgesAt (O := O)).b19ConstitutiveAttributeInheritsDefinitionalEternity
  b20AttributeGroundConstitutesEssence := (mixedBridgesAt (O := O)).b20AttributeGroundConstitutesEssence
  b20DefinitionalEternityMakesGroundConstitutiveOfExistence := (mixedBridgesAt (O := O)).b20DefinitionalEternityMakesGroundConstitutiveOfExistence
  b20c1EternalExistenceMakesItsAspectEternallyTrue := (mixedBridgesAt (O := O)).b20c1EternalExistenceMakesItsAspectEternallyTrue
  b20c2EternalTruthHoldsInAdmissibleCases := (mixedBridgesAt (O := O)).b20c2EternalTruthHoldsInAdmissibleCases
  b20c2GroundTruthCoordinatesAttributeExpression := (mixedBridgesAt (O := O)).b20c2GroundTruthCoordinatesAttributeExpression
  b21ConsequenceUniformInViews := fun _ _ _ _ _ _ _ _ _ _ => trivial
  b21FiniteLimiterSuppliesAlternativeView := by
    intro g a b
    cases b with
    | none => exact (mixedBridgesAt (O := O)).b21FiniteLimiterSuppliesAlternativeView g a none
    | some m => exact (mixedBridgesAt (O := O)).b21FiniteLimiterSuppliesAlternativeView g a (some m)
  b21LimitingViewDoesNotConstituteEffect := (mixedBridgesAt (O := O)).b21LimitingViewDoesNotConstituteEffect
  b21AttributePresentAtAllTimes := (mixedBridgesAt (O := O)).b21AttributePresentAtAllTimes
  b21ConsequencePresentWheneverBaseIs := by
    intro g a b
    cases b with
    | none => exact (mixedBridgesAt (O := O)).b21ConsequencePresentWheneverBaseIs g a none
    | some m => exact (mixedBridgesAt (O := O)).b21ConsequencePresentWheneverBaseIs g a (some m)
  b21UnboundedDurationSupportsCaseExistence := (mixedBridgesAt (O := O)).b21UnboundedDurationSupportsCaseExistence
  b23StableModeHasExplanatoryAttribute := (mixedBridgesAt (O := O)).b23StableModeHasExplanatoryAttribute
  b23ExplanatoryAttributeHasLocalSource := (mixedBridgesAt (O := O)).b23ExplanatoryAttributeHasLocalSource
  b23PredecessorsWellFounded := (mixedBridgesAt (O := O)).b23PredecessorsWellFounded
  b23CompositionPreservesAttributeGrounding := (mixedBridgesAt (O := O)).b23CompositionPreservesAttributeGrounding
  b24SelfCausedThingIsSubstantial := (mixedBridgesAt (O := O)).b24SelfCausedThingIsSubstantial
  b24cIntrinsicDurationEntailsIntrinsicExistence := (mixedBridgesAt (O := O)).b24cIntrinsicDurationEntailsIntrinsicExistence
  b24cUltimateConservationExists := (mixedBridgesAt (O := O)).b24cUltimateConservationExists
  b24cUltimateSustainerIsIntrinsic := (mixedBridgesAt (O := O)).b24cUltimateSustainerIsIntrinsic
  b24cUltimateSustainerCausesDuration := (mixedBridgesAt (O := O)).b24cUltimateSustainerCausesDuration
  b25AbsenceOfEssenceCauseAllowsConceptionWithout := (mixedBridgesAt (O := O)).b25AbsenceOfEssenceCauseAllowsConceptionWithout
  b25ScholNaturalConsequenceIncludesEssenceCause := (mixedBridgesAt (O := O)).b25ScholNaturalConsequenceIncludesEssenceCause
  b25cModalAffectionHasDeterminateAttribute := (mixedBridgesAt (O := O)).b25cModalAffectionHasDeterminateAttribute
  b26DeterminationHasPositiveGround := (mixedBridgesAt (O := O)).b26DeterminationHasPositiveGround
  b26GroundCausesTransferToDetermination := (mixedBridgesAt (O := O)).b26GroundCausesTransferToDetermination
  b27DivineDeterminationIsOperative := (mixedBridgesAt (O := O)).b27DivineDeterminationIsOperative
  b28ActualFiniteDivineEffectIsProduced := (mixedBridgesAt (O := O)).b28ActualFiniteDivineEffectIsProduced
  b28FiniteModeExplanatoryCases := (mixedBridgesAt (O := O)).b28FiniteModeExplanatoryCases
  b28FiniteModifierDeterminesBoth := (mixedBridgesAt (O := O)).b28FiniteModifierDeterminesBoth
  b29ActualNonGodIsProduced := (mixedBridgesAt (O := O)).b29ActualNonGodIsProduced
  b29ConservationFixesExistenceGivenSameOrder := (mixedBridgesAt (O := O)).b29ConservationFixesExistenceGivenSameOrder
  b30IntellectHasTrueIdeas := fun _ _ _ _ => trivial
  b30AgreementMakesObjectActual := fun _ _ => trivial
  b30IdeaInIntellectOccupiesTheObjectAttribute := fun _ _ _ _ _ _ => trivial
  b31ActOfThoughtIsMode := (mixedBridgesAt (O := O)).b31ActOfThoughtIsMode
  b31ActIsUnderThoughtAttribute := (mixedBridgesAt (O := O)).b31ActIsUnderThoughtAttribute
  b32VolitionsFiniteOrStable := (mixedBridgesAt (O := O)).b32VolitionsFiniteOrStable
  b32VolitionRouteUsesThought := (mixedBridgesAt (O := O)).b32VolitionRouteUsesThought
  b32InfiniteVolitionHasDeterminerThroughThought := (mixedBridgesAt (O := O)).b32InfiniteVolitionHasDeterminerThroughThought
  b32ExternalCauseExcludesIntrinsicSufficiency := (mixedBridgesAt (O := O)).b32ExternalCauseExcludesIntrinsicSufficiency
  b33VariantOrderRequiresDifferentGod := (mixedBridgesAt (O := O)).b33VariantOrderRequiresDifferentGod
  b34AspectProfilesSeparate := (mixedBridgesAt (O := O)).b34AspectProfilesSeparate
  b34PowerProfile := (mixedBridgesAt (O := O)).b34PowerProfile
  b34EssenceProfile := (mixedBridgesAt (O := O)).b34EssenceProfile
  b35PowerConceptionHasObjectInProfile := (mixedBridgesAt (O := O)).b35PowerConceptionHasObjectInProfile
  b35EssentialConsequenceNecessarilyExists := (mixedBridgesAt (O := O)).b35EssentialConsequenceNecessarilyExists
  b36ModalExpressionExpressesEssence := (mixedBridgesAt (O := O)).b36ModalExpressionExpressesEssence
  b36ExpressedPowerGivesLocalEffect := (mixedBridgesAt (O := O)).b36ExpressedPowerGivesLocalEffect
  b08s2DefinitionDoesNotFixMultiplicity := (mixedBridgesAt (O := O)).b08s2DefinitionDoesNotFixMultiplicity
  b08s2ActualIndividualHasCause := (mixedBridgesAt (O := O)).b08s2ActualIndividualHasCause
  b08s2PluralCensusHasReason := (mixedBridgesAt (O := O)).b08s2PluralCensusHasReason
  b08s2InternalReasonWouldFixDefinition := (mixedBridgesAt (O := O)).b08s2InternalReasonWouldFixDefinition
  b08s2ExternalCensusReasonTransmitsToIndividuals := (mixedBridgesAt (O := O)).b08s2ExternalCensusReasonTransmitsToIndividuals
  b31sUnderstandingContributesToSelfKnowledge := fun _ _ _ _ _ => trivial
  b33sSameFacultiesFixDecree := (mixedBridgesAt (O := O)).b33sSameFacultiesFixDecree
  b33sActualFacultiesNotSeparateFromEssence := (mixedBridgesAt (O := O)).b33sActualFacultiesNotSeparateFromEssence
  b15sRealPartsAdmitSeparation := (mixedBridgesAt (O := O)).b15sRealPartsAdmitSeparation
  b15sSeparatedRealPartWouldLeaveGap := (mixedBridgesAt (O := O)).b15sSeparatedRealPartWouldLeaveGap
  b17sConstitutiveFacilitySameBearer := (mixedBridgesAt (O := O)).b17sConstitutiveFacilitySameBearer
  b17sEssenceEffectDiffersRespectively := (mixedBridgesAt (O := O)).b17sEssenceEffectDiffersRespectively
  b17sExistenceEffectDiffersRespectively := (mixedBridgesAt (O := O)).b17sExistenceEffectDiffersRespectively
  b11sIntrinsicPowerRespectsReality := (mixedBridgesAt (O := O)).b11sIntrinsicPowerRespectsReality
  b11sStrictPowerIrreflexive := (mixedBridgesAt (O := O)).b11sStrictPowerIrreflexive
  b11sAbsoluteNatureMaximalInIntrinsicPower := (mixedBridgesAt (O := O)).b11sAbsoluteNatureMaximalInIntrinsicPower
  b17sConstitutiveFacilityReceivesObjectiveEssence := (mixedBridgesAt (O := O)).b17sConstitutiveFacilityReceivesObjectiveEssence
  b17sObjectiveEssenceInConstitutiveFacilityIsCaused := (mixedBridgesAt (O := O)).b17sObjectiveEssenceInConstitutiveFacilityIsCaused
  b08s2TrueSubstanceIdeaAtExistenceHasInvariableObject := fun _ _ _ _ _ _ _ => trivial
  b08s2SubstantialAbsenceConceivableHasCase := (mixedBridgesAt (O := O)).b08s2SubstantialAbsenceConceivableHasCase

include existenceSpec in
def targetIdeasExtended [Inhabited O] : EthicaPartI.ExtendedModel :=
  ⟨targetIdeasCore target, targetIdeasBridges target existenceToken existenceSpec⟩

abbrev manyIdeasWithOperation (O : Type) : EthicaPartI :=
  ideasWithTargets O Nat EthicaTarget.existence

abbrev manyIdeasCoreAt {O : Type} : EthicaPartI.CoreModel :=
  targetIdeasCore (O := O) (I := Nat) EthicaTarget.existence

theorem manyIdeasPreI16At {O : Type} : EthicaPartI.BridgesThroughI15 (manyIdeasWithOperation O) :=
  targetIdeasPreI16 EthicaTarget.existence id (fun _ => rfl)

theorem manyIdeasBridgesAt {O : Type} [Inhabited O] : EthicaPartI.BridgeAxioms (manyIdeasWithOperation O) :=
  targetIdeasBridges EthicaTarget.existence id (fun _ => rfl)

def manyIdeasExtendedAt {O : Type} [Inhabited O] : EthicaPartI.ExtendedModel :=
  targetIdeasExtended (O := O) (I := Nat) EthicaTarget.existence id (fun _ => rfl)

abbrev manyIdeas : EthicaPartI := manyIdeasWithOperation Unit
abbrev manyIdeasCore : EthicaPartI.CoreModel := manyIdeasCoreAt (O := Unit)
theorem manyIdeasPreI16 : EthicaPartI.BridgesThroughI15 manyIdeas := manyIdeasPreI16At
theorem manyIdeasBridges : EthicaPartI.BridgeAxioms manyIdeas := manyIdeasBridgesAt (O := Unit)

def manyIdeasExtended : EthicaPartI.ExtendedModel := ⟨manyIdeasCore,manyIdeasBridges⟩

theorem fullPartIWithDistinctExistenceIdeas :
    ∃ i j : manyIdeas.Idea, i ≠ j ∧ manyIdeas.ideatum i ≠ manyIdeas.ideatum j := by
  refine ⟨(0 : Nat),(3 : Nat),(by decide : (0 : Nat) ≠ 3),?_⟩
  intro eq
  exact (by decide : (0 : Nat) ≠ 3) (EthicaTarget.existence.inj eq)

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.manyIdeasBridges
