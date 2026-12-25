namespace EthicaOriginalLocal

inductive IV01Idea where | earlierPositive | laterCorrective
  deriving DecidableEq
def iv01AgreementInDivineScope (_ : IV01Idea) : Prop := True
def iv01Stops (cause ended : IV01Idea) : Prop := cause=.laterCorrective ∧ ended=.earlierPositive
theorem iv01ReplacingAnAppearanceNeedNotBeSelfDestruction :
    iv01AgreementInDivineScope .earlierPositive ∧
    iv01AgreementInDivineScope .laterCorrective ∧
    (∀ i, ¬ iv01Stops i i) ∧
    iv01Stops .laterCorrective .earlierPositive :=
  ⟨trivial,trivial,fun _ h => IV01Idea.noConfusion (h.1.symm.trans h.2),⟨rfl,rfl⟩⟩

theorem iv02ForTheSameAspect
    (passive partialCause ownExplanation : Prop)
    (d2 : passive ↔ partialCause) (d1 : partialCause → ¬ ownExplanation) :
    passive → ¬ ownExplanation :=
  fun h => d1 (d2.mp h)

/-- Powers n/(n+1) by cross multiplication, no floating point. -/
def iv03StrictlyStronger (a b : Nat) : Prop := a*(b+1) < b*(a+1)
theorem iv03IncreasingOrderDoesNotForceUnboundedScale :
    (∀ n, iv03StrictlyStronger n (n+1)) ∧ (∀ n : Nat, n < n+1) := by
  constructor
  · intro n
    change n*(n+1+1) < (n+1)*(n+1)
    rw [Nat.mul_succ, Nat.succ_mul]
    omega
  · exact Nat.lt_succ_self

inductive IV04Agent where | subject | stronger
  deriving DecidableEq
def iv04CanOvercome (x y : IV04Agent) : Prop := x = .stronger ∧ y = .subject
def iv04ActuallyExternallyChanges (_ _ : IV04Agent) : Prop := False
def iv04Finite (_ : IV04Agent) : Prop := True
theorem iv04CapacityDoesNotByItselfGiveAnActualChange :
    iv04Finite .subject ∧ iv04CanOvercome .stronger .subject ∧
    ¬ ∃ c, iv04ActuallyExternallyChanges c .subject :=
  ⟨trivial,⟨rfl,rfl⟩,fun ⟨_,h⟩ => h⟩

/-- Destructive capacity and an admissible transition with Nature's
    preservation taken into account are distinct relations. -/
def iv04CanDestroyInIsolation (outside recipient : Nat) : Prop := recipient < outside
def iv04TotalOrderAllowsExternalChange (outside recipient : Nat) : Prop :=
  iv04CanDestroyInIsolation outside recipient ∧ recipient ≠ 1
def iv04ExistsAt (recipient _time : Nat) : Prop := recipient = 1
def iv04NaturePowerUnbounded (power : Nat) : Prop := ∃ level : Nat, power < level

theorem iv04InfiniteOrderDoesNotRequireInfiniteRecipient :
    (∀ n : Nat, ∃ m, iv04CanDestroyInIsolation m n) ∧
    (∀ n, iv04NaturePowerUnbounded n) ∧
    (∀ t, iv04ExistsAt 1 t) ∧
    (∀ outside, ¬ iv04TotalOrderAllowsExternalChange outside 1) ∧
    (∃ bound : Nat, ∀ _t : Nat, (1 : Nat) ≤ bound) :=
  ⟨fun n => ⟨n+1,Nat.lt_succ_self n⟩,fun n => ⟨n+1,Nat.lt_succ_self n⟩,
   fun _ => rfl,fun _ h => h.2 rfl,⟨1,fun _ => Nat.le_refl 1⟩⟩

def iv05OwnPower (_ : Bool) : Nat := 2
def iv05ExternalPower (_ : Bool) : Nat := 3
def iv05Duration (channel : Bool) : Nat := if channel then 2 else 1
theorem iv05ComparativeStrengthNeedNotDeterminePersistenceAlone :
    iv05OwnPower false = iv05OwnPower true ∧
    iv05ExternalPower false = iv05ExternalPower true ∧
    iv05Duration false ≠ iv05Duration true :=
  ⟨rfl,rfl,by decide⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iv01ReplacingAnAppearanceNeedNotBeSelfDestruction
#print axioms EthicaOriginalLocal.iv02ForTheSameAspect
#print axioms EthicaOriginalLocal.iv03IncreasingOrderDoesNotForceUnboundedScale
#print axioms EthicaOriginalLocal.iv04CapacityDoesNotByItselfGiveAnActualChange
#print axioms EthicaOriginalLocal.iv05ComparativeStrengthNeedNotDeterminePersistenceAlone

#print axioms EthicaOriginalLocal.iv04InfiniteOrderDoesNotRequireInfiniteRecipient
