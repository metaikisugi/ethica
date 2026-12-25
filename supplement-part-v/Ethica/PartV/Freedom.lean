import Ethica.PartV.IntellectualLove
import Ethica.PartIV.Utility

namespace EthicaPartV
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}

/-- The scope is the same mind and love, not the continued occurrence of
    a temporally dated feeling. -/
structure EternalOpposition (L : IntellectualLove N) where
  necessaryExpression : M.Thing → M.Idea → Prop
  contraryToLove : M.Thing → M.Idea → Prop
  canRemoveLove : M.Thing → M.Idea → Prop
  makesWhatIsTrueFalse : M.Thing → M.Idea → Prop
  b37EternalFormalGroundMakesExpressionNecessary : ∀ h i,
    L.mindIsFormalCauseQuaEternal h i → L.eternalLoveAspect i → necessaryExpression h i
  b37RemovalOpposesThisLove : ∀ x i, canRemoveLove x i → contraryToLove x i
  b37OppositionToNecessaryExpressionWouldFalsifyIt : ∀ h i x,
    necessaryExpression h i → contraryToLove x i → makesWhatIsTrueFalse x i
  b37TruthCannotBeMadeFalse : ∀ x i, ¬ makesWhatIsTrueFalse x i

theorem V37 (L : IntellectualLove N) (U : IntuitiveOrder N) (W : EternalOpposition L)
    (h g : M.Thing) (start i : M.Idea)
    (third : U.thirdSource h start i) (formal : L.mindIsFormalCauseQuaEternal h i)
    (love : IntellectuallyLoves L h g i)
    (sameGround : U.thirdSource h start i → L.mindIsFormalCauseQuaEternal h i → L.hasEternalGround i)
    (inheritsAspect : L.hasEternalGround i → IntellectuallyLoves L h g i → L.eternalLoveAspect i) :
    ∀ x, ¬ W.contraryToLove x i ∧ ¬ W.canRemoveLove x i := by
  have eternity := V33 L U h g start i third formal love sameGround inheritsAspect
  have necessary := W.b37EternalFormalGroundMakesExpressionNecessary h i formal eternity
  intro x
  have nc : ¬ W.contraryToLove x i :=
    fun c => W.b37TruthCannotBeMadeFalse x i
      (W.b37OppositionToNecessaryExpressionWouldFalsifyIt h i x necessary c)
  exact ⟨nc,fun r => nc (W.b37RemovalOpposesThisLove x i r)⟩

/-- Comparative degrees are explicit; no cardinality of the eternal mind
    is extracted from the mere existence of an eternal aspect. -/
structure MindComparison (N : EthicaPartII.Vocabulary M) where
  rationalUnderstanding : M.Thing → M.Time → Nat
  eternalShare : M.Thing → M.Time → Nat
  unharmedShare : M.Thing → M.Time → Nat
  badPassivity : M.Thing → M.Time → Nat
  fearOfDeath : M.Thing → M.Time → Nat
  b38KnowledgeIncreasesEternalShare : ∀ h s t,
    rationalUnderstanding h s < rationalUnderstanding h t → eternalShare h s < eternalShare h t
  b38EternalShareIncreasesUnharmedShare : ∀ h s t,
    eternalShare h s < eternalShare h t → unharmedShare h s < unharmedShare h t
  b38UnharmedShareDecreasesBadPassivity : ∀ h s t,
    unharmedShare h s < unharmedShare h t → badPassivity h t < badPassivity h s
  b38SecureIntellectDecreasesFearOfDeath : ∀ h s t,
    unharmedShare h s < unharmedShare h t → fearOfDeath h t < fearOfDeath h s

theorem V38 (R : MindComparison N) (h : M.Thing) (s t : M.Time)
    (more : R.rationalUnderstanding h s < R.rationalUnderstanding h t) :
    R.eternalShare h s < R.eternalShare h t ∧
    R.unharmedShare h s < R.unharmedShare h t ∧
    R.badPassivity h t < R.badPassivity h s ∧ R.fearOfDeath h t < R.fearOfDeath h s := by
  have eternal := R.b38KnowledgeIncreasesEternalShare h s t more
  have immune := R.b38EternalShareIncreasesUnharmedShare h s t eternal
  exact ⟨eternal,immune,R.b38UnharmedShareDecreasesBadPassivity h s t immune,
    R.b38SecureIntellectDecreasesFearOfDeath h s t immune⟩

section Body
open EthicaPartIII EthicaPartIV
variable {A : EthicaPartIII.Vocabulary N} {V : EthicaPartIV.Vocabulary A}

/-- Distinguishes the bodily episode directed to God and its putative
    intellectual aspect; their identification is not V.16. -/
structure BodilyFreedom (U : BodilyUtility V) (L : IntellectualLove N) where
  relativelyFreeOfBadPassion : M.Thing → Prop
  canOrderBodilyAffections : M.Thing → Prop
  routesAffectionsToIdeaOfGod : M.Thing → M.Thing → Prop
  principalLoveEpisode : M.Thing → M.Thing → M.Thing → Prop
  intellectualAspectOf : M.Thing → M.Idea → Prop
  principalPartEternal : M.Thing → Prop
  b39UtilityOfRangeDiminishesBadPassion : ∀ h x y,
    U.benefitsInCapacity h y → U.harmsInCapacity h x →
    U.benefitRank h x < U.benefitRank h y → relativelyFreeOfBadPassion h
  b39ReducedInterferenceAllowsOrdering : ∀ h,
    relativelyFreeOfBadPassion h → canOrderBodilyAffections h
  b39OrderingSuppliesReference : ∀ h g,
    canOrderBodilyAffections h → routesAffectionsToIdeaOfGod h g
  b39GodReferenceMakesThisLovePrincipal : ∀ h g,
    routesAffectionsToIdeaOfGod h g → ∃ e, principalLoveEpisode h g e
  b39EternalAspectRetainsPrincipality : ∀ h g e i,
    principalLoveEpisode h g e → intellectualAspectOf e i → L.eternalLoveAspect i →
    principalPartEternal h

theorem V39 (U : BodilyUtility V) (L : IntellectualLove N) (F : BodilyFreedom U L)
    (h b x y g : M.Thing) (greater : U.bodilyRange b x < U.bodilyRange b y)
    (corresponds : ∀ e, F.principalLoveEpisode h g e →
      ∃ i, F.intellectualAspectOf e i ∧ L.eternalLoveAspect i) :
    F.principalPartEternal h := by
  obtain ⟨benefit,harm,rank⟩ := EthicaPartIV.IV38 U h b x y greater
  have clearScope := F.b39UtilityOfRangeDiminishesBadPassion h x y benefit harm rank
  obtain ⟨e,principal⟩ := F.b39GodReferenceMakesThisLovePrincipal h g
    (F.b39OrderingSuppliesReference h g (F.b39ReducedInterferenceAllowsOrdering h clearScope))
  obtain ⟨i,rel,eternal⟩ := corresponds e principal
  exact F.b39EternalAspectRetainsPrincipality h g e i principal rel eternal

end Body

/-- Here perfection and reality share the same index (II.D6).
    Strict monotonicity plus the single comparable scale gives reflection. -/
theorem V40 (perfection activity passivity : M.Thing → Nat)
    (activityStrict : ∀ x y, perfection x < perfection y → activity x < activity y)
    (passivityStrict : ∀ x y, perfection x < perfection y → passivity y < passivity x)
    (activitySame : ∀ x y, perfection x = perfection y → activity x = activity y)
    (x y : M.Thing) :
    (perfection x < perfection y → activity x < activity y ∧ passivity y < passivity x) ∧
    (activity x < activity y → perfection x < perfection y) := by
  refine ⟨fun lt => ⟨activityStrict x y lt,passivityStrict x y lt⟩,?_⟩
  intro more
  rcases Nat.lt_trichotomy (perfection x) (perfection y) with lt | eq | gt
  · exact lt
  · have same := activitySame x y eq
    omega
  · have less := activityStrict y x gt
    omega

theorem V40c (perfection activity passivity : M.Thing → Nat)
    (activityStrict : ∀ x y, perfection x < perfection y → activity x < activity y)
    (passivityStrict : ∀ x y, perfection x < perfection y → passivity y < passivity x)
    (activitySame : ∀ x y, perfection x = perfection y → activity x = activity y)
    (intellectual imagining : M.Thing)
    (intellectMoreActive : activity imagining < activity intellectual) :
    perfection imagining < perfection intellectual :=
  (V40 perfection activity passivity activityStrict passivityStrict activitySame imagining intellectual).2
    intellectMoreActive

/-- Change the assurance parameter while preserving the reasoned grounds.
    This is epistemic invariance, not a thesis that the mind perishes. -/
structure PracticalReason (N : EthicaPartII.Vocabulary M) where
  practicalGround : M.Thing → Bool → Nat
  deservesPriority : M.Thing → M.Thing → Bool → Prop
  piousOrStrong : M.Thing → M.Thing → Prop
  b41UtilityDoesNotConsultAssurance : ∀ h, practicalGround h false = practicalGround h true
  b41PriorityDependsOnReasonedGround : ∀ h e s t, practicalGround h s = practicalGround h t →
    (deservesPriority h e s ↔ deservesPriority h e t)
  b41FourthPartPriority : ∀ h e, piousOrStrong h e → deservesPriority h e true

theorem V41 (R : PracticalReason N) (h e : M.Thing) (virtue : R.piousOrStrong h e) :
    R.deservesPriority h e false :=
  (R.b41PriorityDependsOnReasonedGround h e false true (R.b41UtilityDoesNotConsultAssurance h)).2
    (R.b41FourthPartPriority h e virtue)

structure Freedom (L : IntellectualLove N) where
  blessed : M.Thing → M.Thing → M.Idea → Prop
  activeLove : M.Thing → M.Idea → Prop
  virtueInAct : M.Thing → M.Idea → Prop
  capacityToRestrain : M.Thing → M.Idea → Prop
  receivedBecauseOfPriorRestraint : M.Thing → M.Idea → Prop
  b42BlessednessIsThisIntellectualLove : ∀ h g i, blessed h g i ↔ IntellectuallyLoves L h g i
  b42IntuitiveLoveIsActive : ∀ h g i, IntellectuallyLoves L h g i → activeLove h i
  b42AdequateActivityIsVirtue : ∀ h i, activeLove h i → virtueInAct h i
  b42AdequateActivityEnablesRestraint : ∀ h i, activeLove h i → capacityToRestrain h i
  b42ActiveFulfillmentNotReceivedAsReward : ∀ h i, activeLove h i →
    L.fulfillmentByUnderstanding h i → ¬ receivedBecauseOfPriorRestraint h i

theorem V42 (L : IntellectualLove N) (U : IntuitiveOrder N) (F : Freedom L)
    (h g : M.Thing) (start i : M.Idea)
    (third : U.thirdSource h start i)
    (acquiescence : U.thirdSource h start i → L.contemplatesSelf h i ∧ L.fulfillmentByUnderstanding h i)
    (knowsCause : L.contemplatesSelf h i → L.seesCauseAsEternal h g i)
    (realityNotImage : L.seesCauseAsEternal h g i → L.notSolelyImaginedAsPresent h i) :
    F.blessed h g i ∧ F.virtueInAct h i ∧ F.capacityToRestrain h i ∧
    ¬ F.receivedBecauseOfPriorRestraint h i := by
  have love := V32c L U h g start i third acquiescence knowsCause realityNotImage
  have active := F.b42IntuitiveLoveIsActive h g i love
  exact ⟨(F.b42BlessednessIsThisIntellectualLove h g i).2 love,
    F.b42AdequateActivityIsVirtue h i active,F.b42AdequateActivityEnablesRestraint h i active,
    F.b42ActiveFulfillmentNotReceivedAsReward h i active love.1⟩

/-- The printed proof's comparative branch, separated from the exclusion
    of acquired merit.  The three comparisons use the same two stages. -/
theorem V42Comparative (R : MindComparison N) (enjoyment control : M.Time → Nat)
    (h : M.Thing) (s t : M.Time) (deeperEnjoyment : enjoyment s < enjoyment t)
    (loveIsUnderstanding : enjoyment s < enjoyment t →
      R.rationalUnderstanding h s < R.rationalUnderstanding h t)
    (controlViaKnowledge : R.rationalUnderstanding h s < R.rationalUnderstanding h t → control s < control t)
    (controlReducesThisPassivity : control s < control t → R.badPassivity h t < R.badPassivity h s) :
    control s < control t ∧ R.badPassivity h t < R.badPassivity h s :=
  ⟨(V03c (R.rationalUnderstanding h) control (R.badPassivity h) s t
      (loveIsUnderstanding deeperEnjoyment) controlViaKnowledge controlReducesThisPassivity).1,
    (V38 R h s t (loveIsUnderstanding deeperEnjoyment)).2.2.1⟩

end EthicaPartV

#print axioms EthicaPartV.V37
#print axioms EthicaPartV.V38
#print axioms EthicaPartV.V39
#print axioms EthicaPartV.V40
#print axioms EthicaPartV.V41
#print axioms EthicaPartV.V42
#print axioms EthicaPartV.V40c
#print axioms EthicaPartV.V42Comparative
