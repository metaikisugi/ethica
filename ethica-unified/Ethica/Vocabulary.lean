import Std

/- A tagged argument is not a second vocabulary. It keeps an effect
   upon a thing's existence distinct from its essence or operation. -/
inductive EthicaTarget (X O : Type u) : Type u where
  | existence : X → EthicaTarget X O
  | essence : X → EthicaTarget X O
  | duration : X → EthicaTarget X O
  | operation : X → O → EthicaTarget X O

inductive EthicaQuantityView where
  | imagined | intellectual
  deriving DecidableEq

/-- The ONLY interpretation signature for Part I. Order of relations
    is fixed here; per-proposition parameter signatures are forbidden. -/
structure EthicaPartI where
  Thing : Type u
  Attribute : Type u
  Kind : Type u
  Case : Type u
  Time : Type u
  Operation : Type u
  Idea : Type u
  DefinitionCase : Type u
  Aspect : Type u
  sameDivineOrder : Case → Case → Prop
  isVolition : Thing → Prop
  isDesire : Thing → Prop
  isLove : Thing → Prop
  thoughtAttribute : Attribute → Prop
  actualIntellect : Thing → Prop
  ideaInIntellect : Idea → Thing → Prop
  ideaUnderAttribute : Idea → Attribute → Prop
  actualCase : Case
  isCase : Case → Prop
  existsIn : Case → Thing → Prop
  existsAtTime : Case → Time → Thing → Prop
  inItself : Thing → Prop
  inThing : Thing → Thing → Prop          -- resident, bearer
  conceivedAsSubstance : Thing → Prop
  conceivedThroughSelf : Thing → Prop
  through : Thing → Thing → Prop          -- conceived object, conceptual ground
  sharesFeature : Thing → Thing → Prop
  isAffectionOf : Thing → Thing → Prop    -- affection, substance
  isAttributeOf : Attribute → Thing → Prop -- attribute, bearer
  attributeNeeds : Attribute → Attribute → Prop
  expressesInfEternalEssence : Attribute → Thing → Prop -- attribute, bearer
  expressesEssenceWithoutNegation : Attribute → Prop
  essenceInvolvesDuration : Thing → Prop
  ultimateConserves : Thing → Thing → Prop
  expressesAttributeDeterminately : Thing → Attribute → Prop
  essenceInvolvesExistence : Thing → Prop
  conceivableNonexistence : Thing → Prop
  sameNatureInKind : Kind → Thing → Thing → Prop
  canLimit : Kind → Thing → Thing → Prop -- kind, limiter, limited
  moreReality : Thing → Thing → Prop     -- more real, less real
  isPositive : Thing → Prop
  properPartOf : Thing → Thing → Prop    -- part, whole
  divisionConceivedThrough : Attribute → Thing → Prop -- attribute, allegedly divisible bearer
  samePartMagnitude : Thing → Thing → Prop -- first part, second part
  sharesWholeNature : Thing → Thing → Prop -- part, whole
  physicalBody : Thing → Prop
  thought : Thing → Prop
  inView : EthicaQuantityView → Thing → Prop
  ownNatureSufficesForExistence : Thing → Prop
  selfAloneDeterminesAction : Thing → Prop
  externallyFixesExistence : Thing → Thing → Prop -- determiner, determined
  incitesAction : Thing → Thing → Prop -- inciter, actor
  isNaturePerfectionOf : Thing → Thing → Prop -- candidate ground, actor
  externallyFixesOperation : Thing → Thing → Prop -- determiner, determined
  admissibleDefinitionReading : DefinitionCase → Prop
  ownDefinitionHolds : DefinitionCase → Thing → Prop
  existsInDefinitionReading : DefinitionCase → Thing → Prop
  attributeDefinitionHolds : DefinitionCase → Attribute → Thing → Prop
  attributeExistsInReading : DefinitionCase → Attribute → Thing → Prop
  powerAspect : Thing → Aspect
  aspectIncludesThing : Thing → Aspect → Thing → Prop
  conceivedInPowerOf : Thing → Thing → Prop -- subject conceived, bearer of power
  expressesAspectDeterminately : Thing → Thing → Aspect → Prop
  followsFromFiniteNature : Thing → Thing → Prop -- modal source, effect
  essenceAspect : Thing → Aspect
  existenceAspect : Thing → Aspect
  constitutiveGround : Attribute → Thing → Aspect
  aspectTrueInReading : DefinitionCase → Thing → Aspect → Prop
  aspectTrueInCase : Case → Thing → Aspect → Prop
  attributeExpressedInCase : Case → Attribute → Thing → Prop
  attributeHoldsAtTime : Case → Time → Attribute → Thing → Prop
  attributeHeldInView : DefinitionCase → Attribute → Thing → Prop
  modificationHeldInView : DefinitionCase → Attribute → Thing → Prop
  viewConstitutesEffect : DefinitionCase → Attribute → Thing → Prop
  viewRelativeToLimiter : DefinitionCase → Attribute → Thing → Prop
  causes : Thing → EthicaTarget Thing Operation → Prop -- cause, target
  operative : Case → Thing → EthicaTarget Thing Operation → Prop -- case, cause, target
  obtains : Case → EthicaTarget Thing Operation → Prop -- case, target
  produces : Thing → Thing → Prop -- producer, product
  dependsForKnowledge : EthicaTarget Thing Operation → Thing → Prop -- effect, cause
  includesInKnowledge : EthicaTarget Thing Operation → Thing → Prop -- effect, cause
  isTrueIdea : Idea → Prop
  ideatum : Idea → EthicaTarget Thing Operation
  agreesWith : Idea → EthicaTarget Thing Operation → Prop
  representsAttribute : Thing → Attribute → Prop -- thing considered as, attribute
  ofAttribute : Thing → Attribute → Prop -- mode, attribute
  followsDirectFromAttribute : Attribute → Thing → Prop -- attribute, effect
  followsUnderModification : Attribute → Thing → Thing → Prop -- attribute, modification, effect
  definitionalConsequence : Thing → Thing → Prop -- definitional subject, consequence
  followsFromNature : Thing → Thing → Prop -- source of nature, effect
  inIntellectScope : Thing → Prop
  necessaryInNature : Thing → Prop
  hasDeterminateExistence : Thing → Prop
  attemptsToUndoDetermination : Case → Thing → Operation → Prop
  determinesThis : Thing → Thing → Operation → Prop -- determiner, actor, operation
  constitutesDetermination : Thing → Thing → Operation → Prop -- factor, actor, operation
  wouldPrevent : Case → Thing → Thing → Prop -- case, obstacle, prevented
  hasInternalObstacle : Thing → Prop
  morePowerToExist : Thing → Thing → Prop -- more powerful, less powerful

  viewedPartOf : EthicaQuantityView → Thing → Thing → Prop := fun _ _ _ => False
  partCanBeAbsentWhileOtherRemains : Thing → Thing → Thing → Prop := fun _ _ _ => False
  vacuumGapBetweenParts : Thing → Thing → Thing → Prop := fun _ _ _ => False
  waterAsMode : Thing → Prop := fun _ => False
  sameEssenceInComparison : Thing → Thing → Prop := fun x y => x = y
  sameExistenceInComparison : Thing → Thing → Prop := fun x y => x = y
  objectiveEssenceInFacility : Thing → Thing → Prop := fun _ _ => False
  isConstitutiveIntellect : Thing → Thing → Prop := fun _ _ => False
  isConstitutiveVolition : Thing → Thing → Prop := fun _ _ => False
  isMotion : Thing → Prop := fun _ => False
  isRest : Thing → Prop := fun _ => False
  possibleIntellect : Thing → Prop := fun _ => False
  advancesKnowledgeOfIntellection : Idea → Thing → Prop := fun _ _ => True
  sameDivineEssenceAcrossCases : Thing → Case → Case → Prop := fun _ _ _ => True
  sameDivineIntellectAcrossCases : Thing → Case → Case → Prop := fun _ _ _ => True
  sameDivineVolitionAcrossCases : Thing → Case → Case → Prop := fun _ _ _ => True
  definitionIsContradictory : Thing → Prop := fun _ => False
  seesDefinitionalContradiction : DefinitionCase → Thing → Prop := fun _ _ => False
  seesDefinitionalConsistency : DefinitionCase → Thing → Prop := fun _ _ => False
  seesCausalOrderFor : DefinitionCase → Thing → Prop := fun _ _ => False
  natureDefinitionFixesMultiplicity : Kind → Thing → Option Nat → Prop := fun _ _ _ => False
  reasonInKindNature : Thing → Kind → Thing → Prop := fun _ _ _ => False
  explainsKindMultiplicity : Thing → Kind → Thing → Option Nat → Prop := fun _ _ _ _ => False

namespace EthicaPartI
variable (M : EthicaPartI)

def Exists (x : M.Thing) : Prop := M.existsIn M.actualCase x

def Given (w : M.Case) (c : M.Thing) (t : EthicaTarget M.Thing M.Operation) : Prop :=
  M.causes c t ∧ M.operative w c t

def DeterminateIn (w : M.Case) (x : M.Thing) (o : M.Operation) : Prop :=
  M.obtains w (.operation x o)

end EthicaPartI
