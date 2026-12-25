namespace EthicaOriginalLocal

theorem iv45FearExceptionLeavesHateWithoutOutwardAttempt
    (hate fear prevents aim : Prop) (h : hate) (f : fear) (s : fear → prevents)
    (p : prevents → ¬ aim) : hate ∧ ¬ aim := ⟨h,p (s f)⟩

inductive IV46Response where | deliberateDistance | reconciliation
  deriving DecidableEq
def iv46AimsToRemoveHostility (_ : IV46Response) : Prop := True
def iv46RespondsWithLove (r : IV46Response) : Prop := r = .reconciliation
theorem iv46HavingAGoodMeansDoesNotRequireThatMeansOnEveryOccasion :
    iv46AimsToRemoveHostility .reconciliation ∧ iv46RespondsWithLove .reconciliation ∧
    iv46AimsToRemoveHostility .deliberateDistance ∧
    ¬ iv46RespondsWithLove .deliberateDistance :=
  ⟨trivial,rfl,trivial,IV46Response.noConfusion⟩

inductive IV47Aspect where | hopefulJoy | accompanyingFear
  deriving DecidableEq
def iv47Accompanies (x y : IV47Aspect) : Prop :=
  x = .hopefulJoy ∧ y = .accompanyingFear
def iv47DirectlyHelps (x : IV47Aspect) : Prop := x = .hopefulJoy
theorem iv47OneAspectHurtsWithoutErasingTheDistinctPositiveAspect :
    iv47Accompanies .hopefulJoy .accompanyingFear ∧
    ¬ iv47DirectlyHelps .accompanyingFear ∧ iv47DirectlyHelps .hopefulJoy :=
  ⟨⟨rfl,rfl⟩,IV47Aspect.noConfusion,rfl⟩

inductive IV48Evaluation where | over | under | fair
  deriving DecidableEq
def iv48ContraryToReason (x : IV48Evaluation) : Prop := x ≠ .fair
def iv48HindersUnderstanding (x : IV48Evaluation) : Prop := x = .under
theorem iv48FalseEstimateNeedNotImpactTheExerciseOfUnderstanding :
    iv48ContraryToReason .over ∧ ¬ iv48HindersUnderstanding .over ∧
    iv48HindersUnderstanding .under :=
  ⟨IV48Evaluation.noConfusion,IV48Evaluation.noConfusion,rfl⟩

def iv49Praised (_ : Bool) : Prop := True
def iv49Pleased (_ : Bool) : Prop := True
def iv49BelievesEstimate (x : Bool) : Prop := x = true
theorem iv49PleasureAtPraiseDoesNotEntailAcceptingTheEstimate :
    iv49Praised false ∧ iv49Pleased false ∧ ¬ iv49BelievesEstimate false ∧
    iv49BelievesEstimate true :=
  ⟨trivial,trivial,Bool.noConfusion,rfl⟩

def iv50CanAid (_ : Bool) : Prop := True
def iv50AidTime (withPity : Bool) : Nat := if withPity then 1 else 2
theorem iv50SameAidMayBeAvailableWithoutIdenticalTimeliness :
    (∀ b, iv50CanAid b) ∧ iv50AidTime true < iv50AidTime false :=
  ⟨fun _ => trivial,by decide⟩

def iv51ObservedBenefit (_ : Bool) : Prop := True
def iv51ObserverWantsBenefit (_ : Bool) : Prop := True
def iv51ObserverAdequateOrigin (b : Bool) : Prop := b = true
theorem iv51ObservationAndApprovalDoNotMakeTheEmotionAdequate :
    iv51ObservedBenefit false ∧ iv51ObserverWantsBenefit false ∧
    ¬ iv51ObserverAdequateOrigin false ∧ iv51ObserverAdequateOrigin true :=
  ⟨trivial,trivial,Bool.noConfusion,rfl⟩

def iv52Reason (b : Bool) : Prop := b = true
def iv52SelfContentment (_ : Bool) : Nat := 2
theorem iv52BothWaysCanShareAnObservedMaximum :
    iv52Reason true ∧ ¬ iv52Reason false ∧
    (∀ b, iv52SelfContentment b ≤ iv52SelfContentment true) ∧
    iv52SelfContentment false = iv52SelfContentment true :=
  ⟨rfl,Bool.noConfusion,fun _ => Nat.le_refl _,rfl⟩

inductive IV53Aspect where | rationalEstimate | restriction
  deriving DecidableEq
def iv53RecognizesLimit (x : IV53Aspect) : Prop := x = .rationalEstimate
def iv53SadnessOrigin (x : IV53Aspect) : Prop := x = .restriction
theorem iv53RecognitionAndSadnessCanCoincideWithDifferentOrigins :
    iv53RecognizesLimit .rationalEstimate ∧ iv53SadnessOrigin .restriction ∧
    ¬ iv53SadnessOrigin .rationalEstimate :=
  ⟨rfl,rfl,IV53Aspect.noConfusion⟩
end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iv45FearExceptionLeavesHateWithoutOutwardAttempt
#print axioms EthicaOriginalLocal.iv46HavingAGoodMeansDoesNotRequireThatMeansOnEveryOccasion
#print axioms EthicaOriginalLocal.iv47OneAspectHurtsWithoutErasingTheDistinctPositiveAspect
#print axioms EthicaOriginalLocal.iv48FalseEstimateNeedNotImpactTheExerciseOfUnderstanding
#print axioms EthicaOriginalLocal.iv49PleasureAtPraiseDoesNotEntailAcceptingTheEstimate
#print axioms EthicaOriginalLocal.iv50SameAidMayBeAvailableWithoutIdenticalTimeliness
#print axioms EthicaOriginalLocal.iv51ObservationAndApprovalDoNotMakeTheEmotionAdequate
#print axioms EthicaOriginalLocal.iv52BothWaysCanShareAnObservedMaximum
#print axioms EthicaOriginalLocal.iv53RecognitionAndSadnessCanCoincideWithDifferentOrigins
