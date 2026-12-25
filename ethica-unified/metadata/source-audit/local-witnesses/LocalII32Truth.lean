/- Local audit of II.32 (CNR 2670–2672). A6 is read in the direction
used in Part I Core: truth entails agreement. No full Part II model
or claim that an unlabelled idea is a false judgment is made. -/
namespace EthicaOriginalLocal

private abbrev target32 (i : Fin 3) : Fin 3 := i
private abbrev cause32 (x y : Fin 3) : Prop := y = x + 1
private abbrev follow32 (j i : Fin 3) : Prop := i = j + 1
private abbrev agreement32 (i x : Fin 3) : Prop := target32 i = x
private abbrev divine32 (i : Fin 3) : Prop := i ≠ 2
private abbrev truth32 (i : Fin 3) : Prop := i = 0

/-- An exact, nontrivial correspondence of causal edges, one represented
idea per object, agreement of all complete-scope ideas, and A6's
forward implication are jointly satisfiable while agreement fails to
entail truth even in that scope. At least one idea is actually true,
and another belongs outside that scope. -/
theorem ii32ExactMatchedOrderAndA6NeedNotYieldTruth :
    (∀ j i, follow32 j i ↔ cause32 (target32 j) (target32 i)) ∧
    (∀ x : Fin 3, ∃ i, target32 i = x ∧ (∀ j, target32 j = x → j = i)) ∧
    (∀ i, divine32 i → ∃ j, follow32 j i) ∧
    (∀ i, divine32 i → agreement32 i (target32 i)) ∧
    (∀ i, truth32 i → agreement32 i (target32 i)) ∧
    (∃ i, divine32 i ∧ truth32 i) ∧ (∃ i, ¬ divine32 i) ∧
    ∃ i, divine32 i ∧ agreement32 i (target32 i) ∧ ¬ truth32 i := by
  refine ⟨fun _ _ => Iff.rfl,fun x => ⟨x,rfl,fun _ h => h⟩,
    ?_,fun _ _ => rfl,fun _ _ => rfl,⟨0,by decide,rfl⟩,⟨2,fun h => h rfl⟩,
    ⟨1,by decide,rfl,by decide⟩⟩
  intro i inScope
  have oneOf : i = 0 ∨ i = 1 := by
    have lt := i.isLt
    have ne2 : i.val ≠ 2 := fun h => inScope (Fin.ext h)
    have coords : i.val = 0 ∨ i.val = 1 := by omega
    exact coords.imp Fin.ext Fin.ext
  rcases oneOf with eq | eq
  · subst i
    exact ⟨2,by decide⟩
  · subst i
    exact ⟨0,by decide⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii32ExactMatchedOrderAndA6NeedNotYieldTruth
