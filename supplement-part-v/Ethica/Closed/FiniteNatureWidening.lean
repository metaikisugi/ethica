import Ethica.Closed.PartII
namespace EthicaPartI
abbrev withMoreFiniteNature (M : EthicaPartI) (R : M.Thing → M.Thing → Prop) : EthicaPartI :=
  { M with followsFromFiniteNature := fun x y => M.followsFromFiniteNature x y ∨ R x y }
abbrev CoreModel.withMoreFiniteNature (S : CoreModel) (R : S.val.Thing → S.val.Thing → Prop) :
    CoreModel :=
  ⟨S.val.withMoreFiniteNature R,
    ⟨S.property.d1,S.property.d2Cross,S.property.d3,S.property.d5,S.property.a1,S.property.a2,
      S.property.a3,S.property.a4,S.property.a5,S.property.a6,S.property.a7⟩⟩

set_option maxHeartbeats 1200000 in
def ExtendedModel.withMoreFiniteNature (S : ExtendedModel) (R : S.val.val.Thing → S.val.val.Thing → Prop) :
    ExtendedModel :=
  ⟨S.val.withMoreFiniteNature R,
    { b36ExpressedPowerGivesLocalEffect := by
        intro g x god expression target
        obtain ⟨y,before⟩ := S.property.b36ExpressedPowerGivesLocalEffect g x god expression target
        exact ⟨y,Or.inl before⟩
      b01KeepsSameBearer := S.property.b01KeepsSameBearer
      b02CommonNeedsOutsideConcept := S.property.b02CommonNeedsOutsideConcept
      b03InclusionOnExistenceTarget := S.property.b03InclusionOnExistenceTarget
      b04SelfInherenceIsSelfConception := S.property.b04SelfInherenceIsSelfConception
      b04OtherInherenceYieldsAConception := S.property.b04OtherInherenceYieldsAConception
      b04ProfilesSeparate := S.property.b04ProfilesSeparate
      b05SharedAttributeMatchesProfiles := S.property.b05SharedAttributeMatchesProfiles
      b05TrueSubstanceIdea := S.property.b05TrueSubstanceIdea
      b05AffectionContrastRequiresReversePriority := S.property.b05AffectionContrastRequiresReversePriority
      b06ProductionMakesEndpointsActual := S.property.b06ProductionMakesEndpointsActual
      b06ProductionIsExistenceCause := S.property.b06ProductionIsExistenceCause
      b07ExistenceCauseCoverage := S.property.b07ExistenceCauseCoverage
      b07ForeignExistenceCauseIsProduction := S.property.b07ForeignExistenceCauseIsProduction
      b06cKnowledgeDependenceOnExistenceTarget := S.property.b06cKnowledgeDependenceOnExistenceTarget
      b08SubstantialEssenceIsActual := S.property.b08SubstantialEssenceIsActual
      b08SameKindLimiterIsSubstantial := S.property.b08SameKindLimiterIsSubstantial
      b08SameKindLimiterSharesAttribute := S.property.b08SameKindLimiterSharesAttribute
      b09CardinalComparison := S.property.b09CardinalComparison
      b09RealityRespectsAttributeEmbedding := S.property.b09RealityRespectsAttributeEmbedding
      b10AttributeDependenceDescends := S.property.b10AttributeDependenceDescends
      b11GodCandidate := S.property.b11GodCandidate
      b11MissingCaseMakesConceivable := S.property.b11MissingCaseMakesConceivable
      b11aNonexistenceHasReason := S.property.b11aNonexistenceHasReason
      b11aInternalObstacleExcludesIntrinsicExistence := S.property.b11aInternalObstacleExcludesIntrinsicExistence
      b11aExternalBlockerIsSubstantialAndPresent := S.property.b11aExternalBlockerIsSubstantialAndPresent
      b11aExternalBlockerSharesFeature := S.property.b11aExternalBlockerSharesFeature
      b11bSomethingActuallyExists := S.property.b11bSomethingActuallyExists
      b11bSubstantialEssenceAcrossCases := S.property.b11bSubstantialEssenceAcrossCases
      b11bLackOfNecessityLowersPower := S.property.b11bLackOfNecessityLowersPower
      b11bNonGodCannotOutpowerGod := S.property.b11bNonGodCannotOutpowerGod
      b12ConceivedDivisionYieldsSplit := S.property.b12ConceivedDivisionYieldsSplit
      b12RetentionUniform := S.property.b12RetentionUniform
      b12RetentionYieldsSubstantialPart := S.property.b12RetentionYieldsSubstantialPart
      b12RetainingInfSelfCausedPartsConstituted := S.property.b12RetainingInfSelfCausedPartsConstituted
      b12IndependentOfPartAllowsSeparation := S.property.b12IndependentOfPartAllowsSeparation
      b12DivisionCannotOmitAComponent := S.property.b12DivisionCannotOmitAComponent
      b12NonretainingSplitHasEqualRefinement := S.property.b12NonretainingSplitHasEqualRefinement
      b12EqualSplitThatLosesNatureDestroysWhole := S.property.b12EqualSplitThatLosesNatureDestroysWhole
      b13ActualCaseAdmissible := S.property.b13ActualCaseAdmissible
      b13RetainedAbsoluteNatureSharesAnAttribute := S.property.b13RetainedAbsoluteNatureSharesAnAttribute
      b13EachDivisibleSubstanceHasTrueDivisionAttribute := S.property.b13EachDivisibleSubstanceHasTrueDivisionAttribute
      b13ScholSubstantialProperPartFinite := S.property.b13ScholSubstantialProperPartFinite
      b14AnyActualSubstanceHasAffirmativeAttribute := S.property.b14AnyActualSubstanceHasAffirmativeAttribute
      b14SubstanceConceptionHasSubstantialBearer := S.property.b14SubstanceConceptionHasSubstantialBearer
      b14c2SubstantialBodyOrThoughtRepresentsAnAttribute := S.property.b14c2SubstantialBodyOrThoughtRepresentsAnAttribute
      b14c2ModalBodyOrThoughtIsUnderABearerAttribute := S.property.b14c2ModalBodyOrThoughtIsUnderABearerAttribute
      bD1CauseCoordinate := S.property.bD1CauseCoordinate
      b16EachIntelligibleThingFollowsDefinition := S.property.b16EachIntelligibleThingFollowsDefinition
      b16DefinitionsHaveNaturalConsequences := S.property.b16DefinitionsHaveNaturalConsequences
      b16AttributesHaveDistinctIntelligibleConsequences := S.property.b16AttributesHaveDistinctIntelligibleConsequences
      b16c1NecessityIsEfficientProduction := S.property.b16c1NecessityIsEfficientProduction
      b17ExternalDeterminerIsOutsideGod := S.property.b17ExternalDeterminerIsOutsideGod
      b17NaturalConsequencesAndUnforcedAction := S.property.b17NaturalConsequencesAndUnforcedAction
      b17c1AlienIncitementIsExternalDetermination := S.property.b17c1AlienIncitementIsExternalDetermination
      b17c2SubstantialSelfCauseSuffices := S.property.b17c2SubstantialSelfCauseSuffices
      b17c2IntrinsicSufficiencyIsSubstantial := S.property.b17c2IntrinsicSufficiencyIsSubstantial
      b18ActualEffectInIntellectScope := S.property.b18ActualEffectInIntellectScope
      b19SubstantialEssenceEntailsExistenceInDefinition := S.property.b19SubstantialEssenceEntailsExistenceInDefinition
      b19ConstitutiveAttributeInheritsDefinitionalEternity := S.property.b19ConstitutiveAttributeInheritsDefinitionalEternity
      b20AttributeGroundConstitutesEssence := S.property.b20AttributeGroundConstitutesEssence
      b20DefinitionalEternityMakesGroundConstitutiveOfExistence := S.property.b20DefinitionalEternityMakesGroundConstitutiveOfExistence
      b20c1EternalExistenceMakesItsAspectEternallyTrue := S.property.b20c1EternalExistenceMakesItsAspectEternallyTrue
      b20c2EternalTruthHoldsInAdmissibleCases := S.property.b20c2EternalTruthHoldsInAdmissibleCases
      b20c2GroundTruthCoordinatesAttributeExpression := S.property.b20c2GroundTruthCoordinatesAttributeExpression
      b21ConsequenceUniformInViews := by
        intro g a b x god attr raw v valid base
        cases b with
        | none => exact S.property.b21ConsequenceUniformInViews g a none x god attr (by simpa only [RawAttributeConsequence] using raw) v valid base
        | some m => exact S.property.b21ConsequenceUniformInViews g a (some m) x god attr (by simpa only [RawAttributeConsequence] using raw) v valid base
      b21FiniteLimiterSuppliesAlternativeView := by
        intro g a b x k y god attr raw infinite different same limit
        cases b with
        | none => exact S.property.b21FiniteLimiterSuppliesAlternativeView g a none x k y god attr (by simpa only [RawAttributeConsequence] using raw) infinite different same limit
        | some m => exact S.property.b21FiniteLimiterSuppliesAlternativeView g a (some m) x k y god attr (by simpa only [RawAttributeConsequence] using raw) infinite different same limit
      b21LimitingViewDoesNotConstituteEffect := S.property.b21LimitingViewDoesNotConstituteEffect
      b21AttributePresentAtAllTimes := S.property.b21AttributePresentAtAllTimes
      b21ConsequencePresentWheneverBaseIs := by
        intro g a b x god attr raw w case_ t base
        cases b with
        | none => exact S.property.b21ConsequencePresentWheneverBaseIs g a none x god attr (by simpa only [RawAttributeConsequence] using raw) w case_ t base
        | some m => exact S.property.b21ConsequencePresentWheneverBaseIs g a (some m) x god attr (by simpa only [RawAttributeConsequence] using raw) w case_ t base
      b21UnboundedDurationSupportsCaseExistence := S.property.b21UnboundedDurationSupportsCaseExistence
      b23StableModeHasExplanatoryAttribute := S.property.b23StableModeHasExplanatoryAttribute
      b23ExplanatoryAttributeHasLocalSource := S.property.b23ExplanatoryAttributeHasLocalSource
      b23PredecessorsWellFounded := S.property.b23PredecessorsWellFounded
      b23CompositionPreservesAttributeGrounding := S.property.b23CompositionPreservesAttributeGrounding
      b24SelfCausedThingIsSubstantial := S.property.b24SelfCausedThingIsSubstantial
      b24cIntrinsicDurationEntailsIntrinsicExistence := S.property.b24cIntrinsicDurationEntailsIntrinsicExistence
      b24cUltimateConservationExists := S.property.b24cUltimateConservationExists
      b24cUltimateSustainerIsIntrinsic := S.property.b24cUltimateSustainerIsIntrinsic
      b24cUltimateSustainerCausesDuration := S.property.b24cUltimateSustainerCausesDuration
      b25AbsenceOfEssenceCauseAllowsConceptionWithout := S.property.b25AbsenceOfEssenceCauseAllowsConceptionWithout
      b25ScholNaturalConsequenceIncludesEssenceCause := S.property.b25ScholNaturalConsequenceIncludesEssenceCause
      b25cModalAffectionHasDeterminateAttribute := S.property.b25cModalAffectionHasDeterminateAttribute
      b26DeterminationHasPositiveGround := S.property.b26DeterminationHasPositiveGround
      b26GroundCausesTransferToDetermination := S.property.b26GroundCausesTransferToDetermination
      b27DivineDeterminationIsOperative := S.property.b27DivineDeterminationIsOperative
      b28ActualFiniteDivineEffectIsProduced := S.property.b28ActualFiniteDivineEffectIsProduced
      b28FiniteModeExplanatoryCases := S.property.b28FiniteModeExplanatoryCases
      b28FiniteModifierDeterminesBoth := S.property.b28FiniteModifierDeterminesBoth
      b29ActualNonGodIsProduced := S.property.b29ActualNonGodIsProduced
      b29ConservationFixesExistenceGivenSameOrder := S.property.b29ConservationFixesExistenceGivenSameOrder
      b30IntellectHasTrueIdeas := S.property.b30IntellectHasTrueIdeas
      b30AgreementMakesObjectActual := by
        intro i agree
        have old := S.property.b30AgreementMakesObjectActual i agree
        change S.val.val.Exists ((S.val.val.withMoreFiniteNature R).TargetBearer (S.val.val.ideatum i))
        cases eq : S.val.val.ideatum i <;> simpa only [eq,TargetBearer] using old
      b30IdeaInIntellectOccupiesTheObjectAttribute := by
        intro g i a god attr object
        apply S.property.b30IdeaInIntellectOccupiesTheObjectAttribute g i a god attr
        change (S.val.val.withMoreFiniteNature R).TargetBearer (S.val.val.ideatum i) = g ∨
          S.val.val.ofAttribute ((S.val.val.withMoreFiniteNature R).TargetBearer (S.val.val.ideatum i)) a at object
        cases eq : S.val.val.ideatum i <;> simpa only [eq,TargetBearer] using object
      b31ActOfThoughtIsMode := S.property.b31ActOfThoughtIsMode
      b31ActIsUnderThoughtAttribute := S.property.b31ActIsUnderThoughtAttribute
      b32VolitionsFiniteOrStable := S.property.b32VolitionsFiniteOrStable
      b32VolitionRouteUsesThought := S.property.b32VolitionRouteUsesThought
      b32InfiniteVolitionHasDeterminerThroughThought := S.property.b32InfiniteVolitionHasDeterminerThroughThought
      b32ExternalCauseExcludesIntrinsicSufficiency := S.property.b32ExternalCauseExcludesIntrinsicSufficiency
      b33VariantOrderRequiresDifferentGod := S.property.b33VariantOrderRequiresDifferentGod
      b34AspectProfilesSeparate := S.property.b34AspectProfilesSeparate
      b34PowerProfile := S.property.b34PowerProfile
      b34EssenceProfile := S.property.b34EssenceProfile
      b35PowerConceptionHasObjectInProfile := S.property.b35PowerConceptionHasObjectInProfile
      b35EssentialConsequenceNecessarilyExists := S.property.b35EssentialConsequenceNecessarilyExists
      b36ModalExpressionExpressesEssence := S.property.b36ModalExpressionExpressesEssence
      b08s2DefinitionDoesNotFixMultiplicity := S.property.b08s2DefinitionDoesNotFixMultiplicity
      b08s2ActualIndividualHasCause := S.property.b08s2ActualIndividualHasCause
      b08s2PluralCensusHasReason := S.property.b08s2PluralCensusHasReason
      b08s2InternalReasonWouldFixDefinition := S.property.b08s2InternalReasonWouldFixDefinition
      b08s2ExternalCensusReasonTransmitsToIndividuals := S.property.b08s2ExternalCensusReasonTransmitsToIndividuals
      b31sUnderstandingContributesToSelfKnowledge := S.property.b31sUnderstandingContributesToSelfKnowledge
      b33sSameFacultiesFixDecree := S.property.b33sSameFacultiesFixDecree
      b33sActualFacultiesNotSeparateFromEssence := S.property.b33sActualFacultiesNotSeparateFromEssence
      b15sRealPartsAdmitSeparation := S.property.b15sRealPartsAdmitSeparation
      b15sSeparatedRealPartWouldLeaveGap := S.property.b15sSeparatedRealPartWouldLeaveGap
      b17sConstitutiveFacilitySameBearer := S.property.b17sConstitutiveFacilitySameBearer
      b17sEssenceEffectDiffersRespectively := S.property.b17sEssenceEffectDiffersRespectively
      b17sExistenceEffectDiffersRespectively := S.property.b17sExistenceEffectDiffersRespectively
      b11sIntrinsicPowerRespectsReality := S.property.b11sIntrinsicPowerRespectsReality
      b11sStrictPowerIrreflexive := S.property.b11sStrictPowerIrreflexive
      b11sAbsoluteNatureMaximalInIntrinsicPower := S.property.b11sAbsoluteNatureMaximalInIntrinsicPower
      b17sConstitutiveFacilityReceivesObjectiveEssence := S.property.b17sConstitutiveFacilityReceivesObjectiveEssence
      b17sObjectiveEssenceInConstitutiveFacilityIsCaused := S.property.b17sObjectiveEssenceInConstitutiveFacilityIsCaused
      b08s2TrueSubstanceIdeaAtExistenceHasInvariableObject := S.property.b08s2TrueSubstanceIdeaAtExistenceHasInvariableObject
      b08s2SubstantialAbsenceConceivableHasCase := S.property.b08s2SubstantialAbsenceConceivableHasCase }⟩
end EthicaPartI
#print axioms EthicaPartI.ExtendedModel.withMoreFiniteNature
