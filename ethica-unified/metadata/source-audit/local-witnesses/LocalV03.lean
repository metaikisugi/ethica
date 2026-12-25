import Ethica.PartII.II20II21

namespace EthicaOriginalLocal

inductive LocalV03Idea where
  | primary | confused | reflection
  deriving DecidableEq

open LocalV03Idea

def v03FormalMode : LocalV03Idea → Nat
  | primary => 10
  | confused => 11
  | reflection => 12

def v03IntentionalObject : LocalV03Idea → Nat
  | primary | confused => 4
  | reflection => 11

/-- The aspect under consideration is the original mental theme, not
numerical identity of the cause-bearing tokens. -/
def v03MentalTheme : LocalV03Idea → Nat
  | primary => 0
  | confused | reflection => 4

def v03United (i : LocalV03Idea) (x : Nat) : Prop := v03IntentionalObject i = x

def v03Adequate (i : LocalV03Idea) : Prop := i ≠ confused

def v03Origin (i : LocalV03Idea) (e : Nat) : Prop :=
  (i = confused ∧ e = 6) ∨ (i = reflection ∧ e = 7)

theorem v03ReflectionAdequate : v03Adequate reflection := by
  intro h
  cases h

def v03Act (e : Nat) : Prop := e = 7
def v03Passion (e : Nat) : Prop := e = 6

theorem v03ActualEffectsClassifiedByOrigin :
    ∀ e, (v03Act e → ∃ i, v03Origin i e ∧ v03Adequate i) ∧
      (v03Passion e → ∃ i, v03Origin i e ∧ ¬ v03Adequate i) := by
  intro e
  exact ⟨fun h => ⟨reflection,.inr ⟨rfl,h⟩,v03ReflectionAdequate⟩,
    fun h => ⟨confused,.inl ⟨rfl,h⟩,fun bad => bad rfl⟩⟩

/-- CNR 8467–8472. The underlying mental theme and both unions
are retained (II.21-style), and III.3 classifies real, distinct
active and passive effects. Adequate reflection does not transfer
its causal role to the former effect when the two ideas are
identified only in content. This test does not assume or refute
numerical identity with preservation of all causal predicates. -/
theorem v03SharingMentalThemeNeedNotTransferAdequateCause :
    v03United primary 4 ∧ v03United confused 4 ∧ v03United reflection (v03FormalMode confused) ∧
    v03IntentionalObject reflection = v03FormalMode confused ∧
    v03MentalTheme reflection = v03MentalTheme confused ∧
    v03Adequate reflection ∧ ¬ v03Adequate confused ∧
    (∀ e, (v03Act e → ∃ i, v03Origin i e ∧ v03Adequate i) ∧
      (v03Passion e → ∃ i, v03Origin i e ∧ ¬ v03Adequate i)) ∧
    v03Origin confused 6 ∧ v03Origin reflection 7 ∧
    v03Act 7 ∧ v03Passion 6 ∧ ¬ v03Origin reflection 6 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,v03ReflectionAdequate,fun p => p rfl,v03ActualEffectsClassifiedByOrigin,
    .inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,rfl,rfl,?_⟩
  rintro (contradiction | wrong)
  · cases contradiction.1
  · exact (by decide : (6 : Nat) ≠ 7) wrong.2

/-- No objection to the transmission when 'same' explicitly means
identity in the causal judgment, not just the same theme. -/
theorem v03StrongIdentityTransfersAdequacyAndOrigin
    (p q : LocalV03Idea) (e : Nat) (same : p = q)
    (adequate : v03Adequate q) (origin : v03Origin p e) :
    v03Adequate p ∧ v03Origin q e :=
  ⟨same.symm ▸ adequate,same ▸ origin⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v03SharingMentalThemeNeedNotTransferAdequateCause
