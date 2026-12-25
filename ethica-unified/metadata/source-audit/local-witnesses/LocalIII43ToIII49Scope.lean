namespace EthicaOriginalLocal

def iii43RetaliatoryHate (original reciprocity : Nat) := max original reciprocity
def iii44RecoveredLove (newLove relief : Nat) := max newLove relief
theorem iii43NoStrictIncreaseUnderSaturatingCombination :
    0 < (1 : Nat) ∧ iii43RetaliatoryHate 3 1 = iii43RetaliatoryHate 3 0 := by decide
theorem iii44GenuineReliefNeedNotIncreaseLoveComparison :
    0 < (1 : Nat) ∧ iii44RecoveredLove 3 1 = iii44RecoveredLove 3 0 := by decide

inductive III45Response where
  | reciprocated | grantsOwnContribution
  deriving DecidableEq
def iii45BelovedIsHated (_ : III45Response) : Prop := True
def iii45BelovedClaimsOwnCause (r : III45Response) : Prop := r = .grantsOwnContribution
def iii45BelovedHatesBack (r : III45Response) : Prop := r = .reciprocated
theorem iii45ImaginedHatredNeedNotMeetIII40Antecedent :
    iii45BelovedIsHated .grantsOwnContribution ∧
    iii45BelovedClaimsOwnCause .grantsOwnContribution ∧
    ¬ iii45BelovedHatesBack .grantsOwnContribution :=
  ⟨trivial,rfl,III45Response.noConfusion⟩

inductive III46Member where
  | conditioned | newPerson
  deriving DecidableEq
def iii46HasClassName (_ : III46Member) : Prop := True
def iii46NameActivatesLearnedAffect (i : III46Member) : Prop := i = .conditioned
theorem iii46ClassNameNeedNotActAsUniformCue :
    (∀ i, iii46HasClassName i) ∧
    iii46NameActivatesLearnedAffect .conditioned ∧
    ¬ iii46NameActivatesLearnedAffect .newPerson :=
  ⟨fun _ => trivial,rfl,III46Member.noConfusion⟩

def iii47Hated (_ : Bool) : Prop := True
def iii47Similar (b : Bool) : Prop := b = true
def iii47SuffersLoss (_ : Bool) : Prop := True
def iii47MournsHatedObject (b : Bool) : Prop := iii47Similar b
theorem iii47ImitationDoesNotEnsureSadnessForEveryHatedObject :
    (∀ b, iii47Similar b → iii47SuffersLoss b → iii47MournsHatedObject b) ∧
    iii47Hated false ∧ iii47SuffersLoss false ∧ ¬ iii47Similar false ∧
    ¬ iii47MournsHatedObject false :=
  ⟨fun _ h _ => h,trivial,trivial,Bool.noConfusion,Bool.noConfusion⟩

def iii48DirectedStrength (attribution : Nat) : Nat := min attribution 2
theorem iii48RemovingSomeAttributionNeedNotStrictlyReduceStrength :
    (2 : Nat) < 3 ∧ iii48DirectedStrength 2 = iii48DirectedStrength 3 := by decide

inductive III49Presentation where
  | imaginedFree | imaginedNecessary
  deriving DecidableEq
def iii49HasOtherCauses (x : III49Presentation) : Prop := x = .imaginedNecessary
def iii49DirectedStrength (_ : III49Presentation) : Nat := 2
theorem iii49AdditionalCausesNeedNotDiluteDirectedValence :
    ¬ iii49HasOtherCauses .imaginedFree ∧ iii49HasOtherCauses .imaginedNecessary ∧
    0 < iii49DirectedStrength .imaginedFree ∧
    iii49DirectedStrength .imaginedFree = iii49DirectedStrength .imaginedNecessary :=
  ⟨III49Presentation.noConfusion,rfl,by decide,rfl⟩
end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iii43NoStrictIncreaseUnderSaturatingCombination
#print axioms EthicaOriginalLocal.iii44GenuineReliefNeedNotIncreaseLoveComparison
#print axioms EthicaOriginalLocal.iii45ImaginedHatredNeedNotMeetIII40Antecedent
#print axioms EthicaOriginalLocal.iii46ClassNameNeedNotActAsUniformCue
#print axioms EthicaOriginalLocal.iii47ImitationDoesNotEnsureSadnessForEveryHatedObject
#print axioms EthicaOriginalLocal.iii48RemovingSomeAttributionNeedNotStrictlyReduceStrength
#print axioms EthicaOriginalLocal.iii49AdditionalCausesNeedNotDiluteDirectedValence
