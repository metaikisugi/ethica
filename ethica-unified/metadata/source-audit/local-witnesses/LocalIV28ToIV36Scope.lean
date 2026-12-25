namespace EthicaOriginalLocal

inductive IV28Object where | god | finite
  deriving DecidableEq
def iv28UltimateGround (x : IV28Object) : Prop := x = .god
def iv28Known (_ : IV28Object) : Prop := True
def iv28Utility (x : IV28Object) : Nat := if x = .finite then 2 else 1
theorem iv28DependenceOfAllObjectsDoesNotOrderUtilityOfKnowing :
    iv28UltimateGround .god ∧
    (∀ x, iv28Known x → iv28UltimateGround .god) ∧
    iv28Known .god ∧ iv28Known .finite ∧ iv28Utility .god < iv28Utility .finite :=
  ⟨rfl,fun _ _ => rfl,trivial,trivial,by decide⟩

theorem iv29NoAffectiveDeterminationAcrossDisjointAttributes
    (modifies sharesAttribute whollyOther : Prop)
    (ii6AtSameOperation : modifies → sharesAttribute)
    (distinction : whollyOther → ¬ sharesAttribute) :
    whollyOther → ¬ modifies :=
  fun h affect => distinction h (ii6AtSameOperation affect)

inductive IV30Agent where | first | second
  deriving DecidableEq
def iv30SharedPower (_ : IV30Agent) : Prop := True
def iv30RestrainsAtSharedAspect (a b : IV30Agent) : Prop := a ≠ b
theorem iv30SharedAspectCanRestrainAnotherWithoutSelfDestruction :
    (∀ x, iv30SharedPower x) ∧
    (∀ x, ¬ iv30RestrainsAtSharedAspect x x) ∧
    iv30RestrainsAtSharedAspect .first .second :=
  ⟨fun _ => trivial,fun _ h => h rfl,IV30Agent.noConfusion⟩

inductive IV31Agent where | actor | other
  deriving DecidableEq
def iv31Agrees (_ _ : IV31Agent) : Prop := True
def iv31Preserves (a b : IV31Agent) : Prop := a = b
theorem iv31PreservingSameKindDoesNotPreserveTheOtherIndividual :
    iv31Agrees .actor .other ∧ (∀ x, iv31Preserves x x) ∧
    ¬ iv31Preserves .actor .other :=
  ⟨trivial,fun _ => rfl,IV31Agent.noConfusion⟩

theorem iv32ExternallySharedLackDoesNotSupplyCommonIntrinsicPower
    (sharedLack commonCapacity accord : Prop)
    (lackNotPower : sharedLack → ¬ commonCapacity) (byNature : accord → commonCapacity) :
    sharedLack → ¬ accord :=
  fun h ha => lackNotPower h (byNature ha)

theorem iv33DifferentResponsesDistinguishSituationalProfiles
    {A B : Type} (response : A → B) (a b : A) (different : response a ≠ response b) :
    a ≠ b :=
  fun h => different (congrArg response h)

inductive IV34Agent where | peter | paul
  deriving DecidableEq
def iv34Hates (a b : IV34Agent) : Prop := a ≠ b
def iv34FearsWorse (a : IV34Agent) : Prop := a = .peter
def iv34AttemptsHarm (a b : IV34Agent) : Prop := iv34Hates a b ∧ ¬ iv34FearsWorse a
theorem iv34ReciprocalHatredDoesNotEnsureReciprocalHarmfulStriving :
    iv34Hates .peter .paul ∧ iv34Hates .paul .peter ∧
    ¬ iv34AttemptsHarm .peter .paul ∧ iv34AttemptsHarm .paul .peter :=
  ⟨IV34Agent.noConfusion,IV34Agent.noConfusion,fun h => h.2 rfl,
   ⟨IV34Agent.noConfusion,IV34Agent.noConfusion⟩⟩

inductive IV35Agent where | first | second
  deriving DecidableEq
def iv35ByReason (_ : IV35Agent) : Prop := True
def iv35ActionUtility (a beneficiary : IV35Agent) : Prop := a = beneficiary
theorem iv35LocalTrueUtilityDoesNotGiveUtilityForEveryPerson :
    (∀ a, iv35ByReason a ∧ iv35ActionUtility a a) ∧
    ¬ iv35ActionUtility .first .second :=
  ⟨fun _ => ⟨trivial,rfl⟩,IV35Agent.noConfusion⟩

def iv36HasCommonKnownObject (_ : Bool) : Prop := True
def iv36Attainment (b : Bool) : Nat := if b then 2 else 1
theorem iv36CommonKnownObjectDoesNotGiveEqualActualEnjoyment :
    (∀ b, iv36HasCommonKnownObject b) ∧
    0 < iv36Attainment false ∧ 0 < iv36Attainment true ∧
    iv36Attainment false ≠ iv36Attainment true :=
  ⟨fun _ => trivial,by decide,by decide,by decide⟩
end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iv28DependenceOfAllObjectsDoesNotOrderUtilityOfKnowing
#print axioms EthicaOriginalLocal.iv29NoAffectiveDeterminationAcrossDisjointAttributes
#print axioms EthicaOriginalLocal.iv30SharedAspectCanRestrainAnotherWithoutSelfDestruction
#print axioms EthicaOriginalLocal.iv31PreservingSameKindDoesNotPreserveTheOtherIndividual
#print axioms EthicaOriginalLocal.iv32ExternallySharedLackDoesNotSupplyCommonIntrinsicPower
#print axioms EthicaOriginalLocal.iv33DifferentResponsesDistinguishSituationalProfiles
#print axioms EthicaOriginalLocal.iv34ReciprocalHatredDoesNotEnsureReciprocalHarmfulStriving
#print axioms EthicaOriginalLocal.iv35LocalTrueUtilityDoesNotGiveUtilityForEveryPerson
#print axioms EthicaOriginalLocal.iv36CommonKnownObjectDoesNotGiveEqualActualEnjoyment
