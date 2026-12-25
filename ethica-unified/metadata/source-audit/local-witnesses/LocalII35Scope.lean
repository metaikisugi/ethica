namespace EthicaOriginalLocal

/-- A relation to the actual circumstance can make an affirmative token
    mistaken even when information for checking it is available.
    The token alone is not an intrinsically false form. -/
def ii35Affirms (judgment : Bool) : Prop := judgment = true
def ii35WrongIn (judgment actual : Bool) : Prop := ii35Affirms judgment ∧ actual = false
def ii35AllRelevantFactorsAvailable (_ _ : Bool) : Prop := True
def ii35HasIntrinsicFalsity (judgment : Bool) : Prop := ∀ actual, ii35WrongIn judgment actual

theorem ii35NoIntrinsicErrorAndNoIgnoranceNeedNotBeLack :
    ii35WrongIn true false ∧
    ¬ ii35HasIntrinsicFalsity true ∧
    ii35AllRelevantFactorsAvailable true false ∧
    ¬ ii35WrongIn true true :=
  ⟨⟨rfl,rfl⟩,fun intrinsic => Bool.noConfusion (intrinsic true).2,
    trivial,fun bad => Bool.noConfusion bad.2⟩

theorem ii35ExhaustivePartitionLeavesPrivation
    (intrinsic ignorance privation : Prop) (cases : intrinsic ∨ ignorance ∨ privation)
    (noIntrinsic : ¬ intrinsic) (noIgnorance : ¬ ignorance) : privation :=
  (cases.resolve_left noIntrinsic).resolve_left noIgnorance

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii35NoIntrinsicErrorAndNoIgnoranceNeedNotBeLack
#print axioms EthicaOriginalLocal.ii35ExhaustivePartitionLeavesPrivation
