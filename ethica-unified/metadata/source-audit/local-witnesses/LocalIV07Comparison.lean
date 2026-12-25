/- IV.7, CNR 6133–6147: test the passage from a stronger contrary bodily
   modification to a stronger contrary affect of the same episode.
   Fixed local comparisons are not a model of all of IV. -/
namespace EthicaOriginalLocal

private abbrev power07 (state : Bool) : Nat := if state then 2 else 1
private abbrev signedChange07 (state : Bool) : Int := if state then 2 else -1
private abbrev affirmedChange07 (i : Bool) : Int := signedChange07 i
private abbrev affStrength07 (_ : Bool) : Nat := 1
private abbrev occurs07 (t state : Bool) : Prop := t = state
private abbrev bodilyOpposite07 (x y : Bool) : Prop := x ≠ y
private abbrev affectOpposite07 (x y : Bool) : Prop := x ≠ y
private abbrev bodilySource07 (cause : Fin 3) (state : Bool) : Prop :=
  cause = (if state then 2 else 0)
private abbrev isExtended07 (cause : Fin 3) : Prop := cause ≠ 1
private abbrev represented07 (i state : Bool) : Prop := i = state
private abbrev perceived07 (_ : Bool) : Prop := True

/-- Give the intervention a bodily cause of its actual opposing state,
   ensure formal opposition has a mental counterpart, and give the
   same episode a perceived idea. No strictly stronger affect follows
   without order preservation for this transition. -/
theorem iv07BodilyStrengthAndPerceptionDoNotGiveAffectiveStrength :
    bodilySource07 2 true ∧ isExtended07 2 ∧
    (∀ c, bodilySource07 c true → isExtended07 c) ∧
    bodilyOpposite07 true false ∧
    (∀ t, occurs07 t false → ¬ occurs07 t true) ∧
    power07 false < power07 true ∧ represented07 true true ∧ perceived07 true ∧
    affirmedChange07 false = -1 ∧ affirmedChange07 true = 2 ∧
    affectOpposite07 true false ∧
    ¬ ∃ i, represented07 i true ∧ perceived07 i ∧ affectOpposite07 i false ∧
      affStrength07 false < affStrength07 i := by
  refine ⟨rfl,by decide,?_,by decide,?_,by decide,rfl,trivial,rfl,rfl,by decide,?_⟩
  · intro c hc
    change c = 2 at hc
    subst c
    decide
  · intro t first second
    exact Bool.noConfusion (first.symm.trans second)
  · rintro ⟨i,_,_,_,strength⟩
    exact (Nat.lt_irrefl 1) strength

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iv07BodilyStrengthAndPerceptionDoNotGiveAffectiveStrength
