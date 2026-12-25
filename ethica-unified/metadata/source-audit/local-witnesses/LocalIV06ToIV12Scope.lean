namespace EthicaOriginalLocal

def iv06RawCause (n : Nat) : Nat := n+2
def iv06OwnPower : Nat := 1
def iv06PassionStrength (n : Nat) : Nat := min n iv06OwnPower
theorem iv06GreaterExteriorNeedNotYieldDominatingRealizedPassion :
    (∀ n, iv06OwnPower < iv06RawCause n) ∧
    (∀ n, iv06PassionStrength (iv06RawCause n) ≤ iv06OwnPower) := by
  exact ⟨fun n => by unfold iv06OwnPower iv06RawCause; omega,fun _ => Nat.min_le_right _ _⟩

/-- The comparative rule may be strictly increasing but bounded above.
    Compare realized proportions by cross multiplication. -/
def iv06RealizedStrict (a b : Nat) : Prop := a*(b+1) < b*(a+1)

theorem iv06EvenStrictResponseCanStayBelowOwnPower :
    (∀ n : Nat, iv06OwnPower < iv06RawCause n) ∧
    (∀ n : Nat, iv06RealizedStrict (iv06RawCause n) (iv06RawCause (n+1))) ∧
    (∀ n : Nat, iv06RawCause n < iv06OwnPower * (iv06RawCause n+1)) := by
  refine ⟨fun n => by unfold iv06OwnPower iv06RawCause; omega,?_ ,?_⟩
  · intro n
    have hs : iv06RawCause (n+1) = iv06RawCause n+1 := by unfold iv06RawCause; omega
    rw [hs]
    unfold iv06RealizedStrict
    rw [Nat.mul_succ, Nat.succ_mul]
    omega
  · intro n
    simp [iv06OwnPower]

inductive IV08Episode where | helps | misleading
  deriving DecidableEq
def iv08FeelsJoyAndKnowsIt (_ : IV08Episode) : Prop := True
def iv08ActuallyUseful (e : IV08Episode) : Prop := e = .helps
theorem iv08AwarenessDoesNotForceActualUtility :
    iv08FeelsJoyAndKnowsIt .misleading ∧ ¬ iv08ActuallyUseful .misleading ∧ iv08ActuallyUseful .helps :=
  ⟨trivial,IV08Episode.noConfusion,rfl⟩

inductive IV09Presentation where | here | neutral | excluded
  deriving DecidableEq
def iv09Here (x : IV09Presentation) : Prop := x = .here
def iv09Excluded (x : IV09Presentation) : Prop := x = .excluded
def iv09Force (x : IV09Presentation) : Nat := if x = .excluded then 1 else 2
theorem iv09AbsenceOfAffirmationNeedNotWeakenAnUnblockedImage :
    iv09Here .here ∧ ¬ iv09Here .neutral ∧ ¬ iv09Excluded .neutral ∧
    iv09Force .here = iv09Force .neutral ∧ iv09Force .excluded < iv09Force .here :=
  ⟨rfl,IV09Presentation.noConfusion,IV09Presentation.noConfusion,rfl,by decide⟩

/-- Presence, absence asserted, and no assertion are distinct even
    when the affected episode has no strict decrease in strength. -/
def iv09SaturatingForce (x : IV09Presentation) : Nat :=
  min 2 (if x = .excluded then 2 else 3)

theorem iv09ExclusionNeedNotStrictlyDecreaseActualStrength :
    iv09Here .here ∧ iv09Excluded .excluded ∧
    iv09SaturatingForce .here = iv09SaturatingForce .excluded ∧
    iv09SaturatingForce .neutral = iv09SaturatingForce .here := ⟨rfl,rfl,rfl,rfl⟩

inductive IV10Distance where | near | distant
  deriving DecidableEq
def iv10Blocker (_ : IV10Distance) : Nat := 1
def iv10Force (d : IV10Distance) : Nat := 2 - iv10Blocker d
theorem iv10TimeLabelsNeedNotVaryTheBlocker :
    IV10Distance.near ≠ IV10Distance.distant ∧
    iv10Blocker .near = iv10Blocker .distant ∧ iv10Force .near = iv10Force .distant :=
  ⟨IV10Distance.noConfusion,rfl,rfl⟩

def iv10Degree (d : IV10Distance) : Nat := if d = .near then 1 else 2
def iv10MeasuredStrength (exclusion : Nat) : Nat := if exclusion = 0 then 2 else 1

theorem iv10PresentAbsentComparisonDoesNotGradeTwoAbsences :
    (∀ n : Nat, 0 < n → iv10MeasuredStrength n < iv10MeasuredStrength 0) ∧
    iv10Degree .near < iv10Degree .distant ∧
    iv10MeasuredStrength (iv10Degree .near) =
      iv10MeasuredStrength (iv10Degree .distant) := by
  refine ⟨?_,by decide,by decide⟩
  intro n hn
  simp [iv10MeasuredStrength, Nat.ne_of_gt hn]

inductive IV11Case where | necessary | possible
  deriving DecidableEq
def iv11AffirmedPresent (_ : IV11Case) : Prop := True
def iv11IsNecessary (x : IV11Case) : Prop := x = .necessary
theorem iv11NonnecessityIsNotDenialOfPresentExistence :
    iv11AffirmedPresent .necessary ∧ iv11AffirmedPresent .possible ∧
    ¬ iv11IsNecessary .possible :=
  ⟨trivial,trivial,IV11Case.noConfusion⟩

inductive IV12Modality where | possible | contingent
  deriving DecidableEq
def iv12Present (_ : IV12Modality) : Prop := False
def iv12CausesInspected (m : IV12Modality) : Prop := m = .possible
def iv12KnowsCauseWillOperate (_ : IV12Modality) : Prop := False
def iv12MeasuredAffect (_ : IV12Modality) : Nat := 1
theorem iv12ConsideringUnknownCausesNeedNotStrengthenAffect :
    ¬ iv12Present .possible ∧ ¬ iv12Present .contingent ∧
    iv12CausesInspected .possible ∧ ¬ iv12CausesInspected .contingent ∧
    ¬ iv12KnowsCauseWillOperate .possible ∧ iv12MeasuredAffect .possible = iv12MeasuredAffect .contingent :=
  ⟨id,id,rfl,IV12Modality.noConfusion,id,rfl⟩
end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iv06GreaterExteriorNeedNotYieldDominatingRealizedPassion
#print axioms EthicaOriginalLocal.iv08AwarenessDoesNotForceActualUtility
#print axioms EthicaOriginalLocal.iv09AbsenceOfAffirmationNeedNotWeakenAnUnblockedImage
#print axioms EthicaOriginalLocal.iv10TimeLabelsNeedNotVaryTheBlocker
#print axioms EthicaOriginalLocal.iv11NonnecessityIsNotDenialOfPresentExistence
#print axioms EthicaOriginalLocal.iv12ConsideringUnknownCausesNeedNotStrengthenAffect

#print axioms EthicaOriginalLocal.iv06EvenStrictResponseCanStayBelowOwnPower
#print axioms EthicaOriginalLocal.iv09ExclusionNeedNotStrictlyDecreaseActualStrength
#print axioms EthicaOriginalLocal.iv10PresentAbsentComparisonDoesNotGradeTwoAbsences
