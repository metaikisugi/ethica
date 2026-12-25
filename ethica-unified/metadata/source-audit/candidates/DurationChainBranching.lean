import Ethica.PartII.II30II31

namespace EthicaOriginalLocal

def auditDurationCause (c x : Nat) : Prop := c = x+1 ∨ (x=4 ∧ c=6)
def auditDurationRelevant (c : Nat) : Prop := c=5
def auditDurationAvailable (c : Nat) : Prop := c≠5

def auditDurationPath (chain : Nat → Nat) : Prop :=
  chain 0 = 4 ∧ ∀ n, chain (n+1) ≠ chain n ∧ auditDurationCause (chain (n+1)) (chain n)
def auditDurationMissing (chain : Nat → Nat) : Prop :=
  ∃ n, auditDurationRelevant (chain (n+1)) ∧ ¬ auditDurationAvailable (chain (n+1))

def auditDurationA (n : Nat) := n+4
def auditDurationB : Nat → Nat
  | 0 => 4
  | n+1 => n+6

theorem auditDurationBValid : auditDurationPath auditDurationB := by
  refine ⟨rfl,?_⟩
  intro n
  cases n with
  | zero => exact ⟨by decide,.inr ⟨rfl,rfl⟩⟩
  | succ n => exact ⟨by change n+1+6 ≠ n+6; omega,.inl rfl⟩

theorem auditDurationSomeMissingButNotEveryChain :
    (∃ s, auditDurationPath s ∧ auditDurationMissing s) ∧
    (∃ s, auditDurationPath s ∧ ∀ n, auditDurationAvailable (s (n+1))) ∧
    ¬ (∀ s, auditDurationPath s → auditDurationMissing s) := by
  refine ⟨⟨auditDurationA,⟨rfl,?_⟩,⟨0,rfl,fun f => f rfl⟩⟩,
    ⟨auditDurationB,auditDurationBValid,?_⟩,?_⟩
  · intro n
    exact ⟨by unfold auditDurationA; omega,.inl (by unfold auditDurationA; omega)⟩
  · intro n
    change n+6 ≠ 5
    omega
  · intro universal
    obtain ⟨n,has,_⟩ := universal auditDurationB auditDurationBValid
    change n+6 = 5 at has
    omega

theorem adequacyExclusionNeedsOnlyOneLegitimateChain
    {X : Type} (valid : (Nat → X) → Prop) (needed accessible : X → Prop)
    (found : ∃ s : Nat → X, valid s ∧ ∃ n, needed (s (n+1)) ∧ ¬ accessible (s (n+1))) :
    ¬ (∀ x, needed x → accessible x) := by
  intro all
  obtain ⟨s,_,n,req,missing⟩ := found
  exact missing (all (s (n+1)) req)

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.auditDurationSomeMissingButNotEveryChain
#print axioms EthicaOriginalLocal.adequacyExclusionNeedsOnlyOneLegitimateChain
