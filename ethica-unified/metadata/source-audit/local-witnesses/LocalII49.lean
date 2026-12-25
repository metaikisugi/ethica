/- A local interpretation of the logical step at CNR 3199–3217. This
does not purport to satisfy every axiom or proposition of Part II. -/
namespace EthicaOriginalLocal

private def mark49 (x : Fin 3) : Bool := decide (x = 2)
private def exist49 (w : Bool) (x : Fin 3) : Prop := mark49 x = w
private def conceive49 (w : Bool) (x : Fin 3) : Prop := mark49 x ≠ w
private def essential49 (x y : Fin 3) : Prop := mark49 x = mark49 y
private def affirmative49 (v : Fin 3) : Prop := v = 0
private def isIdea49 (i : Fin 3) : Prop := i = 1
private def caused49 (p v : Fin 3) : Prop := p = 2 ∧ v = 0

private theorem d2Local49 (x y : Fin 3) :
    essential49 x y ↔ ∀ w : Bool,
      (exist49 w x ↔ exist49 w y) ∧ (conceive49 w x ↔ conceive49 w y) := by
  constructor
  · intro e w
    change mark49 x = mark49 y at e
    unfold exist49 conceive49
    simp [e]
  · intro dep
    exact ((dep (mark49 y)).1).mpr rfl

/-- A designated affirmation and its one concept are co-present and
co-conceivable in both admissible cases. The affirmation has an external
determiner. Those facts do not identify the two coordinates. -/
theorem ii49MutualEssenceNeedNotIdentifyAffirmation :
    (∀ x y, essential49 x y ↔ ∀ w : Bool,
      (exist49 w x ↔ exist49 w y) ∧ (conceive49 w x ↔ conceive49 w y)) ∧
    (∀ v, affirmative49 v → ∃ p, p ≠ v ∧ caused49 p v) ∧
    (∀ v, affirmative49 v → ∃ i, (isIdea49 i ∧ essential49 v i) ∧ (∀ j, isIdea49 j ∧ essential49 v j → j = i)) ∧
    (∀ w v, affirmative49 v → (exist49 w v → ∃ i, isIdea49 i ∧ exist49 w i) ∧
      (conceive49 w v → ∃ i, isIdea49 i ∧ conceive49 w i)) ∧
    ∃ v, affirmative49 v ∧ ¬ ∃ i, isIdea49 i ∧ v = i := by
  refine ⟨d2Local49,?_,?_,?_,?_⟩
  · intro v seeing
    change v = 0 at seeing
    subst v
    exact ⟨2,by decide,⟨rfl,rfl⟩⟩
  · intro v seeing
    change v = 0 at seeing
    subst v
    exact ⟨1,⟨rfl,rfl⟩,fun i hi => hi.1⟩
  · intro w v seeing
    change v = 0 at seeing
    subst v
    have eqv := (d2Local49 0 1).mp rfl w
    exact ⟨fun e => ⟨1,rfl,eqv.1.mp e⟩,fun c => ⟨1,rfl,eqv.2.mp c⟩⟩
  · refine ⟨0,rfl,?_⟩
    rintro ⟨i,concept,same⟩
    exact (by decide : (0 : Fin 3) ≠ 1) (same.trans concept)

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii49MutualEssenceNeedNotIdentifyAffirmation
