namespace EthicaOriginalLocal

def iv54RecallsAsWilled (_ : Bool) : Prop := True
def iv54SadnessNow (_ : Bool) : Prop := True
def iv54EarlierWrongDesire (x : Bool) : Prop := x = true
theorem iv54RegretDoesNotByDefinitionMarkEarlierWrongDesire :
    iv54RecallsAsWilled false ∧ iv54SadnessNow false ∧
    ¬ iv54EarlierWrongDesire false ∧ iv54EarlierWrongDesire true :=
  ⟨trivial,trivial,Bool.noConfusion,rfl⟩

def iv55Inflation (x : Bool) : Nat := if x then 3 else 1
def iv55MisunderstoodMatters (x : Bool) : Nat := if x then 1 else 2
theorem iv55GreaterErrorOnOneDimensionNeedNotGiveGreaterGeneralIgnorance :
    iv55Inflation false < iv55Inflation true ∧
    iv55MisunderstoodMatters true < iv55MisunderstoodMatters false :=
  ⟨by decide,by decide⟩

def iv56UnderstandsOwnReason (_ : Bool) : Prop := True
def iv56GeneralSelfIgnorance (x : Bool) : Nat := if x then 5 else 1
theorem iv56GlobalIgnoranceNeedNotExcludeOneKnownRationalAction :
    (∀ x, iv56GeneralSelfIgnorance x ≤ iv56GeneralSelfIgnorance true) ∧
    iv56UnderstandsOwnReason true :=
  ⟨fun x => by cases x <;> decide,trivial⟩

inductive IV57Company where | flatterer | candid
  deriving DecidableEq
def iv57LikesFlattery (x : IV57Company) : Prop := x = .flatterer
def iv57LikesCompany (_ : IV57Company) : Prop := True
theorem iv57LikingOnePersonForPraiseNeedNotDemandAvoidingAnother :
    iv57LikesFlattery .flatterer ∧
    iv57LikesCompany .flatterer ∧ iv57LikesCompany .candid :=
  ⟨rfl,trivial,trivial⟩

def iv58RationallyApproved (_ : Bool) : Prop := True
def iv58FeelsPride (_ : Bool) : Prop := True
def iv58PrideThroughOwnReason (x : Bool) : Prop := x = true
theorem iv58RationalApprovalDoesNotSetTheCauseOfAnotherPersonsPride :
    iv58RationallyApproved false ∧ iv58FeelsPride false ∧
    ¬ iv58PrideThroughOwnReason false ∧ iv58PrideThroughOwnReason true :=
  ⟨trivial,trivial,Bool.noConfusion,rfl⟩

inductive IV59Motivation where | adequate | passive
  deriving DecidableEq
def iv59CoarseMovement (_ : IV59Motivation) : Nat := 1
def iv59IntentionalOperation (kind : IV59Motivation) : Bool :=
  if kind = .adequate then false else true
theorem iv59SameMovementNeedNotBeSameIntentionalAction :
    iv59CoarseMovement .adequate = iv59CoarseMovement .passive ∧
    iv59IntentionalOperation .adequate ≠ iv59IntentionalOperation .passive :=
  ⟨rfl,by decide⟩

def iv60AffectOnPart (_ : Bool) : Prop := True
def iv60AttendsToWhole (b : Bool) : Prop := b = true
def iv60LocallyAndGloballyUseful (_ : Bool) : Prop := True
theorem iv60LocalOriginDoesNotExcludeAConcurrentWholeAssessment :
    iv60AffectOnPart true ∧ iv60AttendsToWhole true ∧ iv60LocallyAndGloballyUseful true ∧
    iv60AffectOnPart false ∧ ¬ iv60AttendsToWhole false :=
  ⟨trivial,rfl,trivial,trivial,Bool.noConfusion⟩

theorem iv61NoExcessAtTheIdenticalCapacityBound
    (d capacity : Nat) (adequateAtThisMeasure : d ≤ capacity) : ¬ capacity < d :=
  Nat.not_lt_of_ge adequateAtThisMeasure
end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iv54RegretDoesNotByDefinitionMarkEarlierWrongDesire
#print axioms EthicaOriginalLocal.iv55GreaterErrorOnOneDimensionNeedNotGiveGreaterGeneralIgnorance
#print axioms EthicaOriginalLocal.iv56GlobalIgnoranceNeedNotExcludeOneKnownRationalAction
#print axioms EthicaOriginalLocal.iv57LikingOnePersonForPraiseNeedNotDemandAvoidingAnother
#print axioms EthicaOriginalLocal.iv58RationalApprovalDoesNotSetTheCauseOfAnotherPersonsPride
#print axioms EthicaOriginalLocal.iv59SameMovementNeedNotBeSameIntentionalAction
#print axioms EthicaOriginalLocal.iv60LocalOriginDoesNotExcludeAConcurrentWholeAssessment
#print axioms EthicaOriginalLocal.iv61NoExcessAtTheIdenticalCapacityBound
