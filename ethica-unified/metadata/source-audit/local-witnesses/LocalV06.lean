import Ethica.PartV.AffectStrength

namespace EthicaOriginalLocal

/-- A fixed, indefinitely iterated succession of existence and
operation causes. Recognizing that sequence is a separate relation
from allocating an affect to the presented first object. -/
def localV06ExistenceCause (p x : Nat) : Prop := p = x+1
def localV06OperationCause (p x : Nat) : Prop := p = x+1
def localV06UnderstandsCauses (s : Bool) (_ : Nat) : Prop := s = true
def localV06Allocation (_ : Bool) : Nat := 3
def localV06Weight (s : Bool) : Nat :=
  EthicaPartIII.WeightedAttribution 2 (localV06Allocation s)

private theorem localV06StrictChain (x : Nat) :
    ∃ f : Nat → Nat, f 0 = x ∧ ∀ i,
      localV06ExistenceCause (f (i+1)) (f i) ∧
      localV06OperationCause (f (i+1)) (f i) ∧ f i < f (i+1) := by
  refine ⟨fun n => x+n,rfl,?_⟩
  intro n
  exact ⟨rfl,rfl,Nat.lt_succ_self _⟩

/-- CNR 8557–8561. Grant the actual infinite determination and
newly recognizing it, and the nonvacuous comparative laws when a
representation or allocation really changes. They do not force
the actual represented object's share to change. -/
theorem v06UnderstandingDeterminationNeedNotRedistributeThisAffect :
    (∀ x, ∃ f : Nat → Nat, f 0 = x ∧ ∀ i,
      localV06ExistenceCause (f (i+1)) (f i) ∧
      localV06OperationCause (f (i+1)) (f i) ∧ f i < f (i+1)) ∧
    (∀ n, localV06UnderstandsCauses true n ∧ ¬ localV06UnderstandsCauses false n) ∧
    EthicaPartIII.WeightedAttribution 2 3 < EthicaPartIII.WeightedAttribution 2 5 ∧
    (∀ assigned redistributed : Nat, redistributed < assigned →
      EthicaPartIII.WeightedAttribution 2 redistributed <
        EthicaPartIII.WeightedAttribution 2 assigned) ∧
    localV06Weight true = localV06Weight false ∧
    0 < localV06Weight true := by
  refine ⟨localV06StrictChain,fun _ => ⟨rfl,Bool.noConfusion⟩,?_,?_,rfl,?_⟩
  · exact (EthicaPartV.V05 2 5 3 1 1 (by decide) (by decide) (by decide) (by decide)).1
  · intro assigned distributed lt
    exact (EthicaPartIII.III48 2 assigned distributed (by decide) lt).2
  · change 0 < 2*3
    decide

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v06UnderstandingDeterminationNeedNotRedistributeThisAffect
