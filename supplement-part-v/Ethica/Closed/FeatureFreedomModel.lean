import Ethica.Closed.FeatureAspectAudit
import Ethica.PartV.Freedom

namespace EthicaClosed.Audit
open EthicaPartI EthicaPartII EthicaPartII.Audit EthicaPartV

/-- Two reasoning configurations, not two dates in the life of an
eternal idea. The distinguished trace retains the source token and
adds its distinct resolved object. -/
def featureInventory (q : IdeaCoordinate) (after : Bool) : List Nat :=
  if after && (decide (q = Sum.inr 6)) then [4,6] else [4]

def featureIntellectualGain (q : IdeaCoordinate) : Prop :=
  (featureInventory q false).length < (featureInventory q true).length ∧
    (6 : Nat) ∈ featureInventory q true

def featureStageCause (h : Nat) (q : IdeaCoordinate) : Prop :=
  h = 3 ∧ q = Sum.inr 6 ∧ featureAffect.Acts h (featureEpisode.ideaMode q) ∧
    featureAspectKnowledge.knowsGodThrough h (0 : Nat) (Sum.inr 4)

theorem featureActualStageCause : featureStageCause 3 (Sum.inr 6) := by
  obtain ⟨_,_,_,_,_,_,_,_,act,_⟩ := featureActualMindDerivesAnotherEssenceAndActs
  exact ⟨rfl,rfl,act,featureScopedDivineRecognition.1⟩

def featureIntellectualLove : IntellectualLove featureEpisode where
  mindIsFormalCauseQuaEternal h q := featureStageCause h q
  contemplatesSelf h q := featureStageCause h q
  fulfillmentByUnderstanding h q := featureStageCause h q ∧ featureIntellectualGain q
  seesCauseAsEternal (h g : Nat) q := g = 0 ∧ featureStageCause h q
  notSolelyImaginedAsPresent h q :=
    featureStageCause h q ∧ ¬ featureAspectKnowledge.throughBodilyDuration h (4 : Nat) (Sum.inr 4)
  hasEternalGround q := featureBase.ideatum q = .essence (6 : Nat)
  eternalLoveAspect q := featureBase.ideatum q = .essence (6 : Nat) ∧ featureIntellectualGain q
  finitePassiveLove h q := featureAffect.Suffers h (featureEpisode.ideaMode q)
  infinitePerfection (g : Nat) := g = 0
  intellectualInfinity q := featureBase.ideatum q = .essence (6 : Nat)
  representsRestrictedActivity _ _ _ _ := False
  directedToHumanQua _ _ _ := False

def featureIntuitiveOrder : IntuitiveOrder featureEpisode where
  divineContent _ xs := xs.length
  resolvedMode (h x a : Nat) := h = 3 ∧ x = 6 ∧ a = 1
  b24NewCognitiveAspect _ _ _ _ _ _ := Nat.lt_succ_self _
  aptitude _ x := x
  effortForThird _ x := x
  b26DeterminationCarriesAptitudeOrder _ _ _ h := h
  thirdSource h p q := featureDerivation.followsInMind [p] q h ∧ featureStageCause h q
  desiresIntuitiveThrough (h : Nat) src := h = 3 ∧ src = Sum.inr 4
  b28AnIntuitiveGroundMustBeAdequate := by
    intro h src desired
    have e : src = (Sum.inr 4 : IdeaCoordinate) := desired.2
    subst src
    exact featureActualMindDerivesAnotherEssenceAndActs.2.2.2.2.2.1

/-- The same independently described passive effect has baseline
intensity two. A defined mode of coupling, not adequate causation
itself, determines whether deploying the intellectual response lowers it. -/
def featurePressure (coupled useResponse : Bool) (e : Nat) : Nat :=
  if e = 5 then (if coupled && useResponse then 1 else 2) else 0

def featureCanRestrain (coupled : Bool) (h : Nat) (q : IdeaCoordinate) : Prop :=
  featureAffect.Acts h (featureEpisode.ideaMode q) ∧
    ∃ e : Nat, featureAffect.Suffers h e ∧
      featurePressure coupled true e < featurePressure coupled false e

inductive PriorFeatureAction where
  | undergoAffect
  | alreadyRestrained
  deriving DecidableEq

def featureEarlierRecord (h : Nat) : List PriorFeatureAction :=
  if h = 3 then [.undergoAffect] else []

def featureAffordance (h e : Nat) : Prop :=
  h = 3 ∧ e = 106

def featurePractical : EthicaPartIV.Vocabulary featureAffect where
  usefulTo := featureAffordance
  certainlyKnowsUseful := featureAffordance
  blocksHaving (h e x : Nat) := h = 3 ∧ e = 5 ∧ x = 106
  certainlyKnowsObstruction (h e x : Nat) := h = 3 ∧ e = 5 ∧ x = 106
  byEssenceEntailsExistence := featureBase.essenceInvolvesExistence
  byEssenceExcludesExistence _ := False
  knowsCausesSettleProduction _ := True
  pullsToward (h e : Nat) (op : Bool) := h = 3 ∧ ((e = 5 ∧ op = false) ∨ (e = 106 ∧ op = true))
  incompatibleEnds l r := l ≠ r
  temporalAspect _ _ _ _ := False
  appetiteForEnd _ _ := False
  explicableThroughOwnLaws := featureAffect.clearFromCauseAlone
  eligibleSingular := featureBase.hasDeterminateExistence
  powerRank := id

theorem featureIntellectualLoveActuallyOccurs :
    IntellectuallyLoves featureIntellectualLove (3 : Nat) (0 : Nat) (Sum.inr 6) :=
  ⟨⟨featureActualStageCause,by unfold featureIntellectualGain; decide⟩,⟨rfl,featureActualStageCause⟩,
    featureActualStageCause,featureScopedDivineRecognition.2.1⟩

def featureFreedomWithCoupling : Freedom featureIntellectualLove where
  blessed := IntellectuallyLoves featureIntellectualLove
  activeLove := featureStageCause
  virtueInAct h q := featurePractical.VirtuousPower h (featureEpisode.ideaMode q)
  capacityToRestrain := featureCanRestrain true
  receivedBecauseOfPriorRestraint (h : Nat) _ := .alreadyRestrained ∈ featureEarlierRecord h
  b42BlessednessIsThisIntellectualLove _ _ _ := Iff.rfl
  b42IntuitiveLoveIsActive _ _ _ love := love.1.1
  b42AdequateActivityIsVirtue _ _ active := ⟨active.1,active.2.2.1.1,active.2.2.1.2.2⟩
  b42AdequateActivityEnablesRestraint := by
    intro h q active
    have he : h = (3 : Nat) := active.1
    subst h
    obtain ⟨_,_,_,_,_,_,_,_,_,passive⟩ := featureActualMindDerivesAnotherEssenceAndActs
    exact ⟨active.2.2.1,(5 : Nat),passive,by decide⟩
  b42ActiveFulfillmentNotReceivedAsReward := by
    intro h q active _
    have eq : h = (3 : Nat) := active.1
    subst h
    decide

/-- Run the existing V.42 local theorem with the same actual seed,
effect and contrary passive influence. The record above also has
independent data for the successful comparison (two to one). -/
theorem featureV42WithOperativeCoupling :
    featureFreedomWithCoupling.blessed (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    featureFreedomWithCoupling.virtueInAct (3 : Nat) (Sum.inr 6) ∧
    featureFreedomWithCoupling.capacityToRestrain (3 : Nat) (Sum.inr 6) ∧
    ¬ featureFreedomWithCoupling.receivedBecauseOfPriorRestraint (3 : Nat) (Sum.inr 6) :=
  EthicaPartV.V42 featureIntellectualLove featureIntuitiveOrder featureFreedomWithCoupling
    (3 : Nat) (0 : Nat) (Sum.inr 4) (Sum.inr 6)
    ⟨featureActualMindDerivesAnotherEssenceAndActs.1,featureActualStageCause⟩
    (fun route => ⟨route.2,route.2,by unfold featureIntellectualGain; decide⟩)
    (fun reflection => ⟨rfl,reflection⟩)
    (fun known => ⟨known.2,featureScopedDivineRecognition.2.1⟩)

/-- Without the coupling the same intellectual love, adequate act and
passive influence coexist, but switching the response changes no
passive intensity. This tests the restraint bridge, not a contrary
interpretation satisfying all of the V.42 hypotheses. -/
theorem featureV42WithoutCoupling :
    IntellectuallyLoves featureIntellectualLove (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    featureAffect.Acts (3 : Nat) (featureEpisode.ideaMode (Sum.inr 6)) ∧
    featureAffect.Suffers (3 : Nat) (5 : Nat) ∧
    ¬ featureCanRestrain false 3 (Sum.inr 6) := by
  obtain ⟨_,_,_,_,_,_,_,_,act,passive⟩ := featureActualMindDerivesAnotherEssenceAndActs
  refine ⟨featureIntellectualLoveActuallyOccurs,act,passive,?_⟩
  rintro ⟨_,e,_,improve⟩
  change featurePressure false true e < featurePressure false false e at improve
  exact Nat.lt_irrefl _ (show featurePressure false true e < featurePressure false true e from improve)


/-- For V.42's comparative route, the two values of the comparison
coordinate describe the same mind with or without the resolved
response. They do not date eternal knowledge or identify a degree
of agency with the feeling itself. -/
def featureComparativeMind : MindComparison featureEpisode where
  rationalUnderstanding _ stage := (featureInventory (Sum.inr 6) stage).length
  eternalShare _ (stage : Bool) := if stage then 3 else 1
  unharmedShare _ (stage : Bool) := if stage then 2 else 1
  badPassivity _ stage := featurePressure true stage 5
  fearOfDeath _ (stage : Bool) := if stage then 1 else 3
  b38KnowledgeIncreasesEternalShare := by intro _ s t; cases s <;> cases t <;> decide
  b38EternalShareIncreasesUnharmedShare := by intro _ s t; cases s <;> cases t <;> decide
  b38UnharmedShareDecreasesBadPassivity := by intro _ s t; cases s <;> cases t <;> decide
  b38SecureIntellectDecreasesFearOfDeath := by intro _ s t; cases s <;> cases t <;> decide

def featureEnjoyment (stage : Bool) : Nat := if stage then 5 else 2
def featureResponseControl (stage : Bool) : Nat := if stage then 2 else 0

theorem featureV42ComparativeAtThisResponse :
    featureResponseControl false < featureResponseControl true ∧
    featureComparativeMind.badPassivity (3 : Nat) true <
      featureComparativeMind.badPassivity (3 : Nat) false := by
  exact EthicaPartV.V42Comparative featureComparativeMind featureEnjoyment featureResponseControl
    (3 : Nat) false true
    (by decide)
    (fun _ => by change 1 < 2; decide)
    (fun _ => by decide)
    (fun _ => by change 1 < 2; decide)

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.featureV42WithOperativeCoupling
#print axioms EthicaClosed.Audit.featureV42WithoutCoupling

#print axioms EthicaClosed.Audit.featureV42ComparativeAtThisResponse
