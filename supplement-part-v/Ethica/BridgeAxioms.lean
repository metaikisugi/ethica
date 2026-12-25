import Ethica.Statements

namespace EthicaPartI

/-- Every extra semantic commitment of Extended must be registered here.
The fields available now cover the first fragment only. A field is a model
condition, not a global Lean axiom. Its necessity is audited separately. -/
structure BridgesThroughI15 (M : EthicaPartI) : Prop where
  b01KeepsSameBearer :
    ∀ s x, M.Substance s → M.isAffectionOf x s →
      (∃ y, y ≠ x ∧ M.inThing x y ∧ M.through x y) →
      s ≠ x ∧ M.inThing x s ∧ M.through x s
  b02CommonNeedsOutsideConcept :
    ∀ x y, M.Substance x → M.Substance y → M.DisjointAttributes x y →
      M.sharesFeature x y → ∃ z, z ≠ x ∧ M.through x z
  b03InclusionOnExistenceTarget :
    ∀ c x, c ≠ x → M.includesInKnowledge (.existence x) c → M.through x c
  b04SelfInherenceIsSelfConception :
    ∀ x, M.Exists x → M.inItself x → M.conceivedThroughSelf x
  b04OtherInherenceYieldsAConception :
    ∀ x y, M.Exists x → y ≠ x → M.inThing x y →
      ∃ z, z ≠ x ∧ M.inThing x z ∧ M.through x z
  b04ProfilesSeparate :
    ∀ x y, M.Exists x → M.Exists y → M.SubstanceOrMode x → M.SubstanceOrMode y →
      (∀ a, M.AttributeProfile x a ↔ M.AttributeProfile y a) →
      (∀ r m s, M.AffectionProfile x r m s ↔ M.AffectionProfile y r m s) → x = y
  b05SharedAttributeMatchesProfiles :
    ∀ x y a, M.Exists x → M.Exists y → M.Substance x → M.Substance y →
      M.AttributeOf a x → M.AttributeOf a y →
      ∀ b, M.AttributeProfile x b ↔ M.AttributeProfile y b
  b05TrueSubstanceIdea :
    ∀ x, M.Exists x → M.Substance x →
      ∃ i, M.isTrueIdea i ∧ M.ideatum i = .existence x
  b05AffectionContrastRequiresReversePriority :
    ∀ x y, M.Substance x → M.Substance y → M.AffectionContrast x y →
      (∃ i, M.agreesWith i (.existence x)) →
      (∃ j, M.agreesWith j (.existence y)) →
      (¬ ∃ z, z ≠ x ∧ M.through x z) →
      (¬ ∃ z, z ≠ y ∧ M.through y z) →
      (∃ m, M.isAffectionOf m x ∧ M.through x m) ∨
      (∃ m, M.isAffectionOf m y ∧ M.through y m)
  b06ProductionMakesEndpointsActual :
    ∀ c x, M.produces c x → M.Exists c ∧ M.Exists x
  b06ProductionIsExistenceCause :
    ∀ c x, M.produces c x → M.causes c (.existence x)
  b07ExistenceCauseCoverage :
    ∀ x, M.Substance x → ∃ c, M.causes c (.existence x)
  b07ForeignExistenceCauseIsProduction :
    ∀ c x, M.Substance x → c ≠ x → M.causes c (.existence x) → M.produces c x
  b06cKnowledgeDependenceOnExistenceTarget :
    ∀ c x, c ≠ x → M.dependsForKnowledge (.existence x) c → M.through x c
  b08SubstantialEssenceIsActual :
    ∀ x, M.Substance x → M.essenceInvolvesExistence x → M.Exists x
  b08SameKindLimiterIsSubstantial :
    ∀ k x y, M.Substance x → y ≠ x → M.sameNatureInKind k y x →
      M.canLimit k y x → M.Substance y
  b08SameKindLimiterSharesAttribute :
    ∀ k x y, M.Substance x → M.Substance y → y ≠ x →
      M.sameNatureInKind k y x → M.canLimit k y x →
      ∃ a, M.AttributeOf a x ∧ M.AttributeOf a y
  b09CardinalComparison :
    ∀ x y, M.AttrInjection x y ∨ M.AttrInjection y x
  b09RealityRespectsAttributeEmbedding :
    ∀ x y, M.AttrInjection x y → ¬ M.moreReality x y
  b10AttributeDependenceDescends :
    ∀ x a b, M.Substance x → M.AttributeOf a x → b ≠ a →
      M.attributeNeeds a b → ∃ y, y ≠ x ∧ M.through x y
  b11GodCandidate : ∃ g, M.God g
  b11MissingCaseMakesConceivable :
    ∀ g w, M.God g → M.isCase w → ¬ M.existsIn w g → M.conceivableNonexistence g
  b11aNonexistenceHasReason :
    ∀ g w, M.God g → M.isCase w → ¬ M.existsIn w g →
      M.hasInternalObstacle g ∨ ∃ x, x ≠ g ∧ M.wouldPrevent w x g
  b11aInternalObstacleExcludesIntrinsicExistence :
    ∀ g, M.hasInternalObstacle g → ¬ M.essenceInvolvesExistence g
  b11aExternalBlockerIsSubstantialAndPresent :
    ∀ w x g, M.God g → M.isCase w → x ≠ g → M.wouldPrevent w x g →
      M.Substance x ∧ M.existsIn w x
  b11aExternalBlockerSharesFeature :
    ∀ w x g, M.wouldPrevent w x g → M.sharesFeature x g
  b11bSomethingActuallyExists :
    ∃ x, M.Exists x
  b11bSubstantialEssenceAcrossCases :
    ∀ x, M.Substance x → M.essenceInvolvesExistence x → M.ExistsNecessarily x
  b11bLackOfNecessityLowersPower :
    ∀ x g, M.ExistsNecessarily x → M.God g → ¬ M.ExistsNecessarily g →
      M.morePowerToExist x g
  b11bNonGodCannotOutpowerGod :
    ∀ x g, ¬ M.God x → M.God g → ¬ M.morePowerToExist x g
  b12ConceivedDivisionYieldsSplit :
    ∀ s a, M.Substance s → M.AttributeOf a s → M.AttributeDivisibleInTrueConception a s →
      ∃ p q, M.TwoPartDivision s p q
  b12RetentionUniform :
    ∀ s p q, M.TwoPartDivision s p q →
      (M.sharesWholeNature p s ↔ M.sharesWholeNature q s)
  b12RetentionYieldsSubstantialPart :
    ∀ s p, M.Substance s → M.properPartOf p s → M.sharesWholeNature p s → M.Substance p
  b12RetainingInfSelfCausedPartsConstituted :
    ∀ s p q, M.TwoPartDivision s p q → M.sharesWholeNature p s →
      M.sharesWholeNature q s → M.UnlimitedInKind p → M.UnlimitedInKind q →
      M.SelfCause p → M.SelfCause q → M.DisjointAttributes p q → M.produces s p
  b12IndependentOfPartAllowsSeparation :
    ∀ s p, M.Substance s → M.properPartOf p s → ¬ M.sharesFeature p s →
      (∀ a, M.AttributeOf a s → M.AttributeSelfConceived a) →
      M.ExistsWithout s p ∧ ¬ M.through s p
  b12DivisionCannotOmitAComponent :
    ∀ s p q, M.TwoPartDivision s p q →
      ¬ (M.ExistsWithout s p ∧ ¬ M.through s p)
  b12NonretainingSplitHasEqualRefinement :
    ∀ s p q, M.TwoPartDivision s p q → ¬ M.sharesWholeNature p s →
      ¬ M.sharesWholeNature q s →
      ∃ r t, M.TwoPartDivision s r t ∧ M.samePartMagnitude r t ∧
        ¬ M.sharesWholeNature r s ∧ ¬ M.sharesWholeNature t s
  b12EqualSplitThatLosesNatureDestroysWhole :
    ∀ s r t, M.Substance s → M.TwoPartDivision s r t → M.samePartMagnitude r t →
      ¬ M.sharesWholeNature r s → ¬ M.sharesWholeNature t s → ¬ M.Exists s
  b13ActualCaseAdmissible : M.isCase M.actualCase
  b13RetainedAbsoluteNatureSharesAnAttribute :
    ∀ g p, M.God g → M.properPartOf p g → M.sharesWholeNature p g →
      ∃ a, M.AttributeOf a p ∧ M.AttributeOf a g
  b13EachDivisibleSubstanceHasTrueDivisionAttribute :
    ∀ s p q, M.Substance s → M.TwoPartDivision s p q →
      ∃ a, M.AttributeOf a s ∧ M.AttributeDivisibleInTrueConception a s
  b13ScholSubstantialProperPartFinite :
    ∀ s p q, M.Substance s → M.TwoPartDivision s p q → M.Substance p →
      ∃ k, M.FiniteInKind k p
  b14AnyActualSubstanceHasAffirmativeAttribute :
    ∀ s, M.Exists s → M.Substance s →
      ∃ a, M.AttributeOf a s ∧ M.expressesEssenceWithoutNegation a
  b14SubstanceConceptionHasSubstantialBearer :
    ∀ s, M.conceivedAsSubstance s → M.Substance s
  b14c2SubstantialBodyOrThoughtRepresentsAnAttribute :
    ∀ x, M.Exists x → M.Substance x → M.physicalBody x ∨ M.thought x →
      ∃ a, M.AttributeOf a x ∧ M.representsAttribute x a
  b14c2ModalBodyOrThoughtIsUnderABearerAttribute :
    ∀ x s, M.Exists x → M.Substance s → M.isAffectionOf x s →
      M.physicalBody x ∨ M.thought x → ∃ a, M.AttributeOf a s ∧ M.ofAttribute x a
  bD1CauseCoordinate :
    ∀ x, M.Substance x → (M.causes x (.existence x) ↔ M.SelfCause x)

/-- Archived conjunction through I.10, used only to state the strength of countermodels. -/
def PriorBridgeFragment (M : EthicaPartI) : Prop :=
  (∀ s x, M.Substance s → M.isAffectionOf x s → (∃ y, y ≠ x ∧ M.inThing x y ∧ M.through x y) → s ≠ x ∧ M.inThing x s ∧ M.through x s) ∧
  (∀ x y, M.Substance x → M.Substance y → M.DisjointAttributes x y → M.sharesFeature x y → ∃ z, z ≠ x ∧ M.through x z) ∧
  (∀ c x, c ≠ x → M.includesInKnowledge (.existence x) c → M.through x c) ∧
  (∀ x, M.Exists x → M.inItself x → M.conceivedThroughSelf x) ∧
  (∀ x y, M.Exists x → y ≠ x → M.inThing x y → ∃ z, z ≠ x ∧ M.inThing x z ∧ M.through x z) ∧
  (∀ x y, M.Exists x → M.Exists y → M.SubstanceOrMode x → M.SubstanceOrMode y → (∀ a, M.AttributeProfile x a ↔ M.AttributeProfile y a) → (∀ r m s, M.AffectionProfile x r m s ↔ M.AffectionProfile y r m s) → x = y) ∧
  (∀ x y a, M.Exists x → M.Exists y → M.Substance x → M.Substance y → M.AttributeOf a x → M.AttributeOf a y → ∀ b, M.AttributeProfile x b ↔ M.AttributeProfile y b) ∧
  (∀ x, M.Exists x → M.Substance x → ∃ i, M.isTrueIdea i ∧ M.ideatum i = .existence x) ∧
  (∀ x y, M.Substance x → M.Substance y → M.AffectionContrast x y → (∃ i, M.agreesWith i (.existence x)) → (∃ j, M.agreesWith j (.existence y)) → (¬ ∃ z, z ≠ x ∧ M.through x z) → (¬ ∃ z, z ≠ y ∧ M.through y z) → (∃ m, M.isAffectionOf m x ∧ M.through x m) ∨ (∃ m, M.isAffectionOf m y ∧ M.through y m)) ∧
  (∀ c x, M.produces c x → M.Exists c ∧ M.Exists x) ∧
  (∀ c x, M.produces c x → M.causes c (.existence x)) ∧
  (∀ x, M.Substance x → ∃ c, M.causes c (.existence x)) ∧
  (∀ c x, M.Substance x → c ≠ x → M.causes c (.existence x) → M.produces c x) ∧
  (∀ c x, c ≠ x → M.dependsForKnowledge (.existence x) c → M.through x c) ∧
  (∀ x, M.Substance x → M.essenceInvolvesExistence x → M.Exists x) ∧
  (∀ k x y, M.Substance x → y ≠ x → M.sameNatureInKind k y x → M.canLimit k y x → M.Substance y) ∧
  (∀ k x y, M.Substance x → M.Substance y → y ≠ x → M.sameNatureInKind k y x → M.canLimit k y x → ∃ a, M.AttributeOf a x ∧ M.AttributeOf a y) ∧
  (∀ x y, M.AttrInjection x y ∨ M.AttrInjection y x) ∧
  (∀ x y, M.AttrInjection x y → ¬ M.moreReality x y) ∧
  (∀ x a b, M.Substance x → M.AttributeOf a x → b ≠ a → M.attributeNeeds a b → ∃ y, y ≠ x ∧ M.through x y) ∧
  (∀ x, M.Substance x → (M.causes x (.existence x) ↔ M.SelfCause x))

/-- Contributions after I.15 extend the same assumptions and global vocabulary. -/
structure BridgeAxioms (M : EthicaPartI) extends BridgesThroughI15 M where
  b16EachIntelligibleThingFollowsDefinition :
    ∀ g x, M.God g → M.inIntellectScope x → M.definitionalConsequence g x
  b16DefinitionsHaveNaturalConsequences :
    ∀ g x, M.definitionalConsequence g x → M.followsFromNature g x
  b16AttributesHaveDistinctIntelligibleConsequences :
    ∀ g, M.God g →
      ∃ out : {a : M.Attribute // M.AttributeOf a g} → M.Thing,
        (∀ a b, out a = out b → a = b) ∧
        ∀ a, M.inIntellectScope (out a) ∧ M.definitionalConsequence g (out a)
  b16c1NecessityIsEfficientProduction :
    ∀ g x, M.God g → M.inIntellectScope x → M.followsFromNature g x →
      M.causes g (.existence x)
  b17ExternalDeterminerIsOutsideGod :
    ∀ g c, M.God g → c ≠ g → M.externallyFixesOperation c g →
      M.Exists c ∧ ¬ M.InGod g c
  b17NaturalConsequencesAndUnforcedAction :
    ∀ g, M.God g →
      (∀ x, M.inIntellectScope x → M.followsFromNature g x) →
      (∀ c, c ≠ g → ¬ M.externallyFixesOperation c g) →
      M.selfAloneDeterminesAction g
  b17c1AlienIncitementIsExternalDetermination :
    ∀ g c, M.God g → M.incitesAction c g → ¬ M.isNaturePerfectionOf c g →
      c ≠ g ∧ M.externallyFixesOperation c g
  b17c2SubstantialSelfCauseSuffices :
    ∀ x, M.Substance x → M.ExistsNecessarily x → M.SelfCause x →
      M.ownNatureSufficesForExistence x
  b17c2IntrinsicSufficiencyIsSubstantial :
    ∀ x, M.ownNatureSufficesForExistence x → M.Substance x
  b18ActualEffectInIntellectScope :
    ∀ g x, M.God g → M.Exists x → x ≠ g → M.inIntellectScope x
  b19SubstantialEssenceEntailsExistenceInDefinition :
    ∀ g k, M.Substance g → M.essenceInvolvesExistence g →
      M.admissibleDefinitionReading k → M.ownDefinitionHolds k g →
      M.existsInDefinitionReading k g
  b19ConstitutiveAttributeInheritsDefinitionalEternity :
    ∀ g a, M.God g → M.AttributeOf a g → M.Eternal g → M.AttributeEternal a g
  b20AttributeGroundConstitutesEssence :
    ∀ g a, M.God g → M.AttributeOf a g →
      M.constitutiveGround a g = M.essenceAspect g
  b20DefinitionalEternityMakesGroundConstitutiveOfExistence :
    ∀ g a, M.God g → M.AttributeOf a g → M.Eternal g → M.AttributeEternal a g →
      M.constitutiveGround a g = M.existenceAspect g
  b20c1EternalExistenceMakesItsAspectEternallyTrue :
    ∀ g, M.God g → M.Eternal g → M.AspectEternallyTrue g (M.existenceAspect g)
  b20c2EternalTruthHoldsInAdmissibleCases :
    ∀ g p, M.God g → M.AspectEternallyTrue g p →
      ∀ w, M.isCase w → M.aspectTrueInCase w g p
  b20c2GroundTruthCoordinatesAttributeExpression :
    ∀ g a w, M.God g → M.AttributeOf a g → M.isCase w →
      (M.aspectTrueInCase w g (M.constitutiveGround a g) ↔ M.attributeExpressedInCase w a g)
  b21ConsequenceUniformInViews :
    ∀ g a b x, M.God g → M.AttributeOf a g → M.RawAttributeConsequence a b x →
      ∀ v, M.admissibleDefinitionReading v → M.AttributeBaseInView g a b v →
        M.viewConstitutesEffect v a x
  b21FiniteLimiterSuppliesAlternativeView :
    ∀ g a b x k y, M.God g → M.AttributeOf a g → M.RawAttributeConsequence a b x →
      (∀ m, b = some m → M.StableInfiniteEffect m) →
      y ≠ x → M.sameNatureInKind k y x → M.canLimit k y x →
      ∃ v, M.admissibleDefinitionReading v ∧ M.AttributeBaseInView g a b v ∧
        M.viewRelativeToLimiter v a y
  b21LimitingViewDoesNotConstituteEffect :
    ∀ a v x k y, M.viewRelativeToLimiter v a y → y ≠ x → M.canLimit k y x →
      ¬ M.viewConstitutesEffect v a x
  b21AttributePresentAtAllTimes :
    ∀ g a, M.God g → M.AttributeOf a g → M.ExistsNecessarily g → M.AttributeEternal a g →
      (∀ w v, M.isCase w → M.isCase v →
        (M.attributeExpressedInCase w a g ↔ M.attributeExpressedInCase v a g)) →
      ∀ w, M.isCase w → ∀ t, M.attributeHoldsAtTime w t a g
  b21ConsequencePresentWheneverBaseIs :
    ∀ g a b x, M.God g → M.AttributeOf a g → M.RawAttributeConsequence a b x →
      ∀ w, M.isCase w → ∀ t, M.AttributeBaseAtTime g a b w t →
        M.existsAtTime w t x
  b21UnboundedDurationSupportsCaseExistence :
    ∀ x, M.EndlesslyDurable x → M.ExistsNecessarily x
  b23StableModeHasExplanatoryAttribute :
    ∀ g x, M.God g → M.Mode x → M.StableInfiniteEffect x →
      M.InGod g x → M.ConceivedThroughGod g x →
      ∃ a, M.AttributeOf a g ∧ M.ofAttribute x a
  b23ExplanatoryAttributeHasLocalSource :
    ∀ g a x, M.God g → M.AttributeOf a g → M.AttributeEternal a g →
      M.ofAttribute x a → M.StableInfiniteEffect x →
        M.followsDirectFromAttribute a x ∨ ∃ p, M.InfiniteModePredecessor a p x
  b23PredecessorsWellFounded :
    ∀ g a, M.God g → M.AttributeOf a g → WellFounded (M.InfiniteModePredecessor a)
  b23CompositionPreservesAttributeGrounding :
    ∀ a r p x, M.StableInfiniteEffect r → M.StableInfiniteEffect p →
      M.StableInfiniteEffect x → M.followsUnderModification a r p →
      M.followsUnderModification a p x → M.followsUnderModification a r x
  b24SelfCausedThingIsSubstantial :
    ∀ x, M.SelfCause x → M.Substance x
  b24cIntrinsicDurationEntailsIntrinsicExistence :
    ∀ x, M.essenceInvolvesDuration x → M.essenceInvolvesExistence x
  b24cUltimateConservationExists :
    ∀ x, M.Exists x → ¬ M.essenceInvolvesDuration x → ∃ s, M.ultimateConserves s x
  b24cUltimateSustainerIsIntrinsic :
    ∀ s x, M.ultimateConserves s x → M.SelfCause s
  b24cUltimateSustainerCausesDuration :
    ∀ s x, M.ultimateConserves s x → M.causes s (.duration x)
  b25AbsenceOfEssenceCauseAllowsConceptionWithout :
    ∀ g x, M.God g → M.Mode x → ¬ M.causes g (.essence x) → ¬ M.through x g
  b25ScholNaturalConsequenceIncludesEssenceCause :
    ∀ g x, M.God g → M.inIntellectScope x → M.followsFromNature g x → M.causes g (.essence x)
  b25cModalAffectionHasDeterminateAttribute :
    ∀ g x, M.God g → M.isAffectionOf x g →
      ∃ a, M.AttributeOf a g ∧ M.ofAttribute x a ∧ M.expressesAttributeDeterminately x a
  b26DeterminationHasPositiveGround :
    ∀ g w x o, M.God g → M.isCase w → M.DeterminateIn w x o →
      ∃ f, M.Exists f ∧ f ≠ g ∧ M.isPositive f ∧ M.constitutesDetermination f x o
  b26GroundCausesTransferToDetermination :
    ∀ g f x o, M.God g → M.isPositive f → M.constitutesDetermination f x o →
      M.causes g (.essence f) → M.causes g (.existence f) → M.determinesThis g x o
  b27DivineDeterminationIsOperative :
    ∀ g w x o, M.God g → M.isCase w → M.determinesThis g x o →
      M.Given w g (.operation x o)
  b28ActualFiniteDivineEffectIsProduced :
    ∀ g x, M.God g → M.FiniteDeterminate x → M.causes g (.existence x) → M.produces g x
  b28FiniteModeExplanatoryCases :
    ∀ g w a x o, M.God g → M.isCase w → M.AttributeOf a g →
      M.isAffectionOf x g → M.ofAttribute x a → M.FiniteDeterminate x →
      M.determinesThis g x o → M.causes g (.duration x) →
      M.followsDirectFromAttribute a x ∨
        ∃ p, M.ofAttribute p a ∧ M.followsUnderModification a p x ∧
          (M.StableInfiniteEffect p ∨ M.FiniteDeterminate p)
  b28FiniteModifierDeterminesBoth :
    ∀ a w p x o, M.isCase w → M.FiniteDeterminate p → M.FiniteDeterminate x →
      M.ofAttribute p a → M.followsUnderModification a p x →
      p ≠ x ∧ M.causes p (.existence x) ∧ M.determinesThis p x o ∧
        ∃ op, M.DeterminateIn w p op
  b29ActualNonGodIsProduced :
    ∀ g x, M.God g → M.Exists x → x ≠ g → M.causes g (.existence x) → M.produces g x
  b29ConservationFixesExistenceGivenSameOrder :
    ∀ g x w v, M.God g → M.ultimateConserves g x → M.causes g (.duration x) →
      M.isCase w → M.isCase v → M.sameDivineOrder w v → (M.existsIn w x ↔ M.existsIn v x)
  b30IntellectHasTrueIdeas :
    ∀ x i, M.actualIntellect x → M.ideaInIntellect i x → M.isTrueIdea i
  b30AgreementMakesObjectActual :
    ∀ i, M.agreesWith i (M.ideatum i) → M.Exists (M.TargetBearer (M.ideatum i))
  b30IdeaInIntellectOccupiesTheObjectAttribute :
    ∀ g i a, M.God g → M.AttributeOf a g →
      (M.TargetBearer (M.ideatum i) = g ∨ M.ofAttribute (M.TargetBearer (M.ideatum i)) a) →
      M.ideaUnderAttribute i a
  b31ActOfThoughtIsMode :
    ∀ x, M.Exists x → M.ActOfThought x → M.Mode x
  b31ActIsUnderThoughtAttribute :
    ∀ g x, M.God g → M.Exists x → M.ActOfThought x → M.Mode x →
      M.ConceivedThroughGod g x → ∃ a, M.AttributeOf a g ∧ M.thoughtAttribute a ∧ M.ofAttribute x a
  b32VolitionsFiniteOrStable :
    ∀ x, M.Exists x → M.isVolition x → M.FiniteDeterminate x ∨ M.StableInfiniteEffect x
  b32VolitionRouteUsesThought :
    ∀ a x, M.isVolition x → M.ofAttribute x a → M.AbsoluteRootRoute a x → M.thoughtAttribute a
  b32InfiniteVolitionHasDeterminerThroughThought :
    ∀ g a x o, M.God g → M.AttributeOf a g → M.thoughtAttribute a →
      M.isVolition x → M.AbsoluteRootRoute a x →
      M.causes g (.existence x) ∧ M.determinesThis g x o
  b32ExternalCauseExcludesIntrinsicSufficiency :
    ∀ c x o, c ≠ x → M.causes c (.existence x) → M.determinesThis c x o →
      ¬ M.ownNatureSufficesForExistence x
  b33VariantOrderRequiresDifferentGod :
    ∀ g w v, M.God g → M.isCase w → M.isCase v →
      (∀ x, M.inIntellectScope x → M.followsFromNature g x) →
      ¬ M.sameDivineOrder w v → ∃ d, M.God d ∧ d ≠ g
  b34AspectProfilesSeparate :
    ∀ g p q, M.God g →
      (∀ x, M.aspectIncludesThing g p x ↔ M.aspectIncludesThing g q x) → p = q
  b34PowerProfile :
    ∀ g, M.God g → M.SelfCause g → ∀ x,
      M.aspectIncludesThing g (M.powerAspect g) x ↔
        (x = g ∨ M.inIntellectScope x ∧ M.causes g (.existence x))
  b34EssenceProfile :
    ∀ g, M.God g → M.SelfCause g → ∀ x,
      M.aspectIncludesThing g (M.essenceAspect g) x ↔
        (x = g ∨ M.inIntellectScope x ∧ M.followsFromNature g x)
  b35PowerConceptionHasObjectInProfile :
    ∀ g x, M.God g → M.conceivedInPowerOf x g → M.aspectIncludesThing g (M.powerAspect g) x
  b35EssentialConsequenceNecessarilyExists :
    ∀ g x, M.God g → M.inIntellectScope x → M.followsFromNature g x → M.ExistsNecessarily x
  b36ModalExpressionExpressesEssence :
    ∀ g x a, M.God g → M.isAffectionOf x g → M.AttributeOf a g →
      M.expressesAttributeDeterminately x a → M.expressesAspectDeterminately x g (M.essenceAspect g)
  b36ExpressedPowerGivesLocalEffect :
    ∀ g x, M.God g → M.expressesAspectDeterminately x g (M.powerAspect g) →
      (∃ target, M.inIntellectScope target ∧ M.followsFromNature g target) →
      ∃ y, M.followsFromFiniteNature x y

  -- I.8s2 notes II–IV. The individual-coverage and collective-reason
  -- bridges are distinct, as are a reason's location and its transmission.
  b08s2DefinitionDoesNotFixMultiplicity :
    ∀ k x size, ¬ M.natureDefinitionFixesMultiplicity k x size
  b08s2ActualIndividualHasCause :
    ∀ x, M.Exists x → ∃ c, M.causes c (.existence x)
  b08s2PluralCensusHasReason :
    ∀ k x size, M.PluralCensus k x → M.CensusSize k x size →
      (∀ y, M.CensusMember k x y → ∃ c, M.causes c (.existence y)) →
      ∃ r, M.ActualCensusReason r k x size
  b08s2InternalReasonWouldFixDefinition :
    ∀ c k x size, M.ActualCensusReason c k x size → M.reasonInKindNature c k x →
      M.natureDefinitionFixesMultiplicity k x size
  b08s2ExternalCensusReasonTransmitsToIndividuals :
    ∀ c k x size, M.ActualCensusReason c k x size → ¬ M.reasonInKindNature c k x →
      ∀ y, M.CensusMember k x y → c ≠ y ∧ M.causes c (.existence y)

  b31sUnderstandingContributesToSelfKnowledge :
    ∀ x i, M.Exists x → M.actualIntellect x → M.ideaInIntellect i x →
      M.advancesKnowledgeOfIntellection i x

  b33sSameFacultiesFixDecree :
    ∀ g w v, M.God g → M.isCase w → M.isCase v →
      M.sameDivineIntellectAcrossCases g w v → M.sameDivineVolitionAcrossCases g w v →
      M.sameDivineOrder w v
  b33sActualFacultiesNotSeparateFromEssence :
    ∀ g w v, M.God g → M.isCase w → M.isCase v → M.sameDivineEssenceAcrossCases g w v →
      M.sameDivineIntellectAcrossCases g w v ∧ M.sameDivineVolitionAcrossCases g w v

  b15sRealPartsAdmitSeparation :
    ∀ s p q, M.Substance s → M.TwoPartDivision s p q →
      M.partCanBeAbsentWhileOtherRemains s p q
  b15sSeparatedRealPartWouldLeaveGap :
    ∀ s p q, M.physicalBody s → M.TwoPartDivision s p q →
      M.partCanBeAbsentWhileOtherRemains s p q → M.vacuumGapBetweenParts s p q
  b17sConstitutiveFacilitySameBearer :
    ∀ g d, M.God g → (M.isConstitutiveIntellect g d ∨ M.isConstitutiveVolition g d) → d = g
  b17sEssenceEffectDiffersRespectively :
    ∀ c x, c ≠ x → M.causes c (.essence x) → ¬ M.sameEssenceInComparison c x
  b17sExistenceEffectDiffersRespectively :
    ∀ c x, c ≠ x → M.causes c (.existence x) → ¬ M.sameExistenceInComparison c x

  b11sIntrinsicPowerRespectsReality :
    ∀ x y, M.moreReality x y → M.morePowerToExist x y
  b11sStrictPowerIrreflexive :
    ∀ x, ¬ M.morePowerToExist x x

  b11sAbsoluteNatureMaximalInIntrinsicPower :
    ∀ g, M.God g → ∀ x, ¬ M.morePowerToExist x g
  b17sConstitutiveFacilityReceivesObjectiveEssence :
    ∀ g d x, M.God g → (M.isConstitutiveIntellect g d ∨ M.isConstitutiveVolition g d) →
      M.Exists x → M.Mode x → M.objectiveEssenceInFacility d x
  b17sObjectiveEssenceInConstitutiveFacilityIsCaused :
    ∀ g d x, M.God g → (M.isConstitutiveIntellect g d ∨ M.isConstitutiveVolition g d) →
      M.objectiveEssenceInFacility d x → M.causes d (.essence x)

  b08s2TrueSubstanceIdeaAtExistenceHasInvariableObject :
    ∀ x i, M.Substance x → M.isTrueIdea i → M.ideatum i = .existence x →
      M.ExistsNecessarily x
  b08s2SubstantialAbsenceConceivableHasCase :
    ∀ x, M.Substance x → M.conceivableNonexistence x →
      ∃ w, M.isCase w ∧ ¬ M.existsIn w x

def ExtendedModel := {S : CoreModel // S.val.BridgeAxioms}

end EthicaPartI
