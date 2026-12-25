namespace EthicaOriginalLocal

/-- In this local reading, the body is 1 and the additional actual
    putative object is 0. Each object has an actual effect. The body's
    and the extra object's effects may both be of a perceptible kind. -/
def ii13Effect (x y : Nat) : Prop :=
  y = (if x = 0 then 2 else x + 1)

def ii13Body (x : Nat) : Prop := 0 < x
def ii13Direct (x : Nat) : Prop := x = 0 ∨ x = 1
def ii13PerceivesEffect (y : Nat) : Prop := 2 ≤ y

/-- Admit every occurrence of either primary object's effect as
    represented in the mind (a strong II.12 reading), not just that
    each object can have a consequence. II.A5 restricts the kind of
    the perceived effect; it does not identify which object produced it. -/
theorem ii13I36AndII12EffectsNeedNotExcludeAnotherObject :
    ii13Body 1 ∧ ii13Direct 1 ∧ ii13Direct 0 ∧
    (∀ x, ∃ y, ii13Effect x y ∧ x < y) ∧
    (∀ x y, ii13Direct x → ii13Effect x y → ii13PerceivesEffect y) ∧
    (∀ y, ii13PerceivesEffect y → ii13Body y) ∧
    ii13Effect 1 2 ∧ ii13Effect 0 2 ∧ ii13PerceivesEffect 2 ∧
    ¬ ii13Body 0 := by
  refine ⟨(by decide : 0 < 1),.inr rfl,.inl rfl,?_,?_,?_,rfl,rfl,(by decide : 2 ≤ 2),(by decide : ¬ 0 < 0)⟩
  · intro x
    by_cases zero : x = 0
    · subst x
      exact ⟨2,rfl,by decide⟩
    · refine ⟨x+1,?_ ,Nat.lt_succ_self x⟩
      unfold ii13Effect
      rw [if_neg zero]
  · intro x y direct effect
    rcases direct with eq | eq
    · subst x
      have h : y = 2 := effect
      exact h.symm ▸ (by decide : 2 ≤ 2)
    · subst x
      have h : y = 2 := effect
      exact h.symm ▸ (by decide : 2 ≤ 2)
  · intro y seen
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) seen

/-- A genuinely diagnostic effect would suffice: A5 forbids perceiving
    it, and II.12 requires perceiving it for the putative object. -/
theorem ii13DiagnosticEffectExcludesExtraObject
    {T : Type} (effect perceived allowed : T → Prop)
    (ii12 : ∀ y, effect y → perceived y)
    (axiom5 : ∀ y, perceived y → allowed y)
    (diagnostic : ∃ y, effect y ∧ ¬ allowed y) : False := by
  obtain ⟨y,caused,excluded⟩ := diagnostic
  exact excluded (axiom5 y (ii12 y caused))

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii13I36AndII12EffectsNeedNotExcludeAnotherObject
#print axioms EthicaOriginalLocal.ii13DiagnosticEffectExcludesExtraObject

namespace EthicaOriginalLocal

/-- In the first argument the two scopes have distinct primary objects.
    The effect is still recognized in both: its occurrence is genuinely
    in the body route and in the other object's route. -/
def ii13SelectedObject (own : Bool) : Nat := if own then 0 else 1

def ii13QuaMind (own : Bool) (occurrence : Nat) : Prop :=
  ii13Effect (ii13SelectedObject own) occurrence

theorem ii13BodyAffectionCanBeKnownInOverlappingScopes :
    ii13SelectedObject true ≠ 1 ∧
    ii13SelectedObject false = 1 ∧
    ii13Effect 1 2 ∧
    ii13QuaMind false 2 ∧ ii13QuaMind true 2 := by
  exact ⟨(by decide : (0 : Nat) ≠ 1),rfl,rfl,rfl,rfl⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii13BodyAffectionCanBeKnownInOverlappingScopes
