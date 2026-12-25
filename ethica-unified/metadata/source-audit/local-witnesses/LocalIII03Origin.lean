/- Local audit of III.3 (CNR 3703–3713).
   The finite model gives the cited steps their local, operative readings;
   it does not assert the complete semantics of Part II or Part III. -/
namespace EthicaOriginalLocal

private abbrev seen03 (_ : Bool) : Prop := True
private abbrev component03 (_ : Bool) : Prop := True
private abbrev clear03 (i : Bool) : Prop := i = true
private abbrev source03 (i : Bool) (e : Fin 4) : Prop := e = (if i then 0 else 1)
private abbrev active03 (e : Fin 4) : Prop := e = 0 ∨ e = 2
private abbrev passive03 (e : Fin 4) : Prop := e = 1 ∨ e = 3

private theorem noIdeaForSecondPair03 (i : Bool) :
    ¬ source03 i 2 ∧ ¬ source03 i 3 := by
  cases i <;> decide

/-- Two different, perceived constituents include an adequate and an
inadequate idea. Both have an effect, and III.1 governs all effects
actually traced to either one. A further action and a further passion
remain without a traced origin. In particular the scope of III.1
cannot be inverted into an effect-to-idea existence statement. -/
theorem iii03CompositionAndIII1DoNotLocateSameEffect :
    (∃ i j, i ≠ j ∧ component03 i ∧ component03 j ∧ seen03 i ∧ seen03 j ∧
      clear03 i ∧ ¬ clear03 j) ∧
    (∀ i, seen03 i → (∃ e, source03 i e) ∧
      ∀ e, source03 i e → (clear03 i → active03 e) ∧ (¬ clear03 i → passive03 e)) ∧
    (∀ e, active03 e → ¬ passive03 e) ∧
    (∃ e, active03 e ∧ ¬ ∃ i, seen03 i ∧ source03 i e) ∧
    (∃ e, passive03 e ∧ ¬ ∃ i, seen03 i ∧ source03 i e) := by
  refine ⟨⟨true,false,by decide,trivial,trivial,trivial,trivial,rfl,by decide⟩,?_,?_,?_,?_⟩
  · intro i _
    cases i
    · refine ⟨⟨1,rfl⟩,?_⟩
      intro e traced
      change e = 1 at traced
      subst e
      exact ⟨fun h => False.elim (Bool.noConfusion h),fun _ => Or.inl rfl⟩
    · refine ⟨⟨0,rfl⟩,?_⟩
      intro e traced
      change e = 0 at traced
      subst e
      exact ⟨fun _ => Or.inl rfl,fun h => False.elim (h rfl)⟩
  · intro e ha hp
    change e = 0 ∨ e = 2 at ha
    change e = 1 ∨ e = 3 at hp
    rcases ha with h | h <;> rcases hp with h' | h'
    all_goals exact (by decide : _ ≠ _) (h.symm.trans h')
  · exact ⟨2,Or.inr rfl,fun ⟨i,_,derivation⟩ => (noIdeaForSecondPair03 i).1 derivation⟩
  · exact ⟨3,Or.inr rfl,fun ⟨i,_,derivation⟩ => (noIdeaForSecondPair03 i).2 derivation⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iii03CompositionAndIII1DoNotLocateSameEffect
