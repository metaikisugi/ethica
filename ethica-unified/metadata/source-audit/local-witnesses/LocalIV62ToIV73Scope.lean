namespace EthicaOriginalLocal

inductive IV62Time where | past | present | future
  deriving DecidableEq
def iv62Certain (_ : IV62Time) : Prop := True
def iv62Strength (t : IV62Time) : Nat := if t = .present then 3 else 1
theorem iv62CertaintyDoesNotDetermineIntensityAcrossTimes :
    (∀ t, iv62Certain t) ∧ iv62Strength .future ≠ iv62Strength .present :=
  ⟨fun _ => trivial,by decide⟩

theorem iv63NoReasonAsTheIdenticalFearMotive
    (fearMotivates actsByReason : Prop) (rationalNotFear : actsByReason → ¬ fearMotivates) :
    fearMotivates → ¬ actsByReason :=
  fun h r => rationalNotFear r h

inductive IV64Idea where | experientialSadness | adequateCausalUnderstanding
  deriving DecidableEq
def iv64UnderstandsCause (i : IV64Idea) : Prop := i = .adequateCausalUnderstanding
def iv64IsFeltAwareness (i : IV64Idea) : Prop := i = .experientialSadness
theorem iv64AdequateUnderstandingCanConcernTheSameEpisodeWithoutBeingTheFeeling :
    iv64UnderstandsCause .adequateCausalUnderstanding ∧
    iv64IsFeltAwareness .experientialSadness ∧
    ¬ iv64IsFeltAwareness .adequateCausalUnderstanding :=
  ⟨rfl,rfl,IV64Idea.noConfusion⟩

inductive IV65Good where | lesser | greater
  deriving DecidableEq
def iv65Value (x : IV65Good) : Nat := if x = .greater then 2 else 1
def iv65BothFeasible (_ : IV65Good) : Prop := True
def iv65Blocks (_ _ : IV65Good) : Prop := False
theorem iv65RankingGoodsDoesNotMakeThemIncompatible :
    iv65Value .lesser < iv65Value .greater ∧
    (∀ x, iv65BothFeasible x) ∧ ¬ iv65Blocks .lesser .greater :=
  ⟨by decide,fun _ => trivial,id⟩

theorem iv66TimeNeutralEvaluationAndGivenPreferenceCompose
    {A : Type} (chosen : A → A → Prop) (now uncertain later : A)
    (asSameComparison : chosen now uncertain ↔ chosen now later)
    (given : chosen now uncertain) : chosen now later :=
  asSameComparison.mp given

def iv67Fearful (_ : Bool) : Prop := False
def iv67DeathThoughts (subjectDeath : Bool) : Nat := if subjectDeath then 2 else 1
theorem iv67NoFearDoesNotRankSubjectsOfThought :
    (∀ b, ¬ iv67Fearful b) ∧ iv67DeathThoughts false < iv67DeathThoughts true :=
  ⟨fun _ h => h,by decide⟩

def iv68RecognizesUsefulness (_ : Bool) : Prop := True
def iv68FormsBadConcept (_ : Bool) : Prop := False
theorem iv68HavingNoBadConceptDoesNotErasePositiveUsefulness :
    (∀ b, iv68RecognizesUsefulness b) ∧ (∀ b, ¬ iv68FormsBadConcept b) :=
  ⟨fun _ => trivial,fun _ h => h⟩

def iv69Resistance (_ : Bool) : Nat := 1
def iv69AppliedPower (protective : Bool) : Nat := if protective then 3 else 2
theorem iv69EqualObstaclesCanBeOvercomeByTwoUnequalSufficientPowers :
    iv69Resistance true = iv69Resistance false ∧
    iv69Resistance true < iv69AppliedPower true ∧
    iv69Resistance false < iv69AppliedPower false ∧
    iv69AppliedPower true ≠ iv69AppliedPower false :=
  ⟨rfl,by decide,by decide,by decide⟩

/-- Both defenses must strictly exceed the identical threat level;
    their feasible strengths occupy different discrete levels. -/
def iv69FeasibleDefense (withdrawal : Bool) (strength : Nat) : Prop :=
  strength = (if withdrawal then 3 else 2)
def iv69Succeeded (withdrawal : Bool) (strength : Nat) : Prop :=
  iv69FeasibleDefense withdrawal strength ∧ iv69Resistance withdrawal < strength

theorem iv69EqualResistanceDoesNotFixEqualFeasibleThreshold :
    iv69Resistance true = iv69Resistance false ∧
    iv69Succeeded true 3 ∧ iv69Succeeded false 2 ∧
    (∀ n, iv69Succeeded true n → 3 ≤ n) ∧
    (∀ n, iv69Succeeded false n → 2 ≤ n) := by
  exact ⟨rfl,⟨rfl,by decide⟩,⟨rfl,by decide⟩,
    fun n h => h.1.symm ▸ Nat.le_refl 3,
    fun n h => h.1.symm ▸ Nat.le_refl 2⟩

def iv70IgnorantGiver (_ : Bool) : Prop := True
def iv70ExpectsReturn (b : Bool) : Prop := b = true
theorem iv70IgnoranceDoesNotMakeEveryFavorConditional :
    iv70IgnorantGiver false ∧ ¬ iv70ExpectsReturn false ∧ iv70ExpectsReturn true :=
  ⟨trivial,Bool.noConfusion,rfl⟩

def iv71Free (b : Bool) : Prop := b = true
def iv71ObservedGratitude (_ : Bool) : Nat := 2
theorem iv71ExtremalObservedGratitudeDoesNotImplyFreedom :
    iv71Free true ∧ ¬ iv71Free false ∧
    (∀ b, iv71ObservedGratitude b ≤ iv71ObservedGratitude true) ∧
    iv71ObservedGratitude false = iv71ObservedGratitude true :=
  ⟨rfl,Bool.noConfusion,fun _ => Nat.le_refl _,rfl⟩

def iv72ChoiceRationalInCase (b : Bool) : Prop := b = true
theorem iv72CaseWiseRationalityDoesNotMakeOneChoiceRationalInEveryCase :
    iv72ChoiceRationalInCase true ∧ ¬ (∀ b, iv72ChoiceRationalInCase b) :=
  ⟨rfl,fun h => Bool.noConfusion (h false)⟩

def iv73WantsJointRule (_ : Bool) : Prop := True
def iv73RealizedFreedom (publicCase : Bool) : Nat := if publicCase then 1 else 2
theorem iv73DesiringCooperativeLawDoesNotGuaranteeRealizedFreedom :
    (∀ b, iv73WantsJointRule b) ∧ iv73RealizedFreedom true < iv73RealizedFreedom false :=
  ⟨fun _ => trivial,by decide⟩
end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iv62CertaintyDoesNotDetermineIntensityAcrossTimes
#print axioms EthicaOriginalLocal.iv63NoReasonAsTheIdenticalFearMotive
#print axioms EthicaOriginalLocal.iv64AdequateUnderstandingCanConcernTheSameEpisodeWithoutBeingTheFeeling
#print axioms EthicaOriginalLocal.iv65RankingGoodsDoesNotMakeThemIncompatible
#print axioms EthicaOriginalLocal.iv66TimeNeutralEvaluationAndGivenPreferenceCompose
#print axioms EthicaOriginalLocal.iv67NoFearDoesNotRankSubjectsOfThought
#print axioms EthicaOriginalLocal.iv68HavingNoBadConceptDoesNotErasePositiveUsefulness
#print axioms EthicaOriginalLocal.iv69EqualObstaclesCanBeOvercomeByTwoUnequalSufficientPowers
#print axioms EthicaOriginalLocal.iv70IgnoranceDoesNotMakeEveryFavorConditional
#print axioms EthicaOriginalLocal.iv71ExtremalObservedGratitudeDoesNotImplyFreedom
#print axioms EthicaOriginalLocal.iv72CaseWiseRationalityDoesNotMakeOneChoiceRationalInEveryCase
#print axioms EthicaOriginalLocal.iv73DesiringCooperativeLawDoesNotGuaranteeRealizedFreedom

#print axioms EthicaOriginalLocal.iv69EqualResistanceDoesNotFixEqualFeasibleThreshold
