/- Local audit of V.34's corollary, with love tokens and times kept
separate. Retains the local classifications of V.33 and V.34, not the
whole theory about eternal thought. -/
namespace EthicaOriginalLocal

private abbrev intel34 (x : Fin 3) : Prop := x = 0
private abbrev eternal34 (x : Fin 3) : Prop := x = 0 ∨ x = 2
private abbrev passive34 (x : Fin 3) : Prop := x = 1
private abbrev occurs34 (x : Fin 3) (t : Bool) : Prop := x = 1 ∧ t = false
private abbrev body34 (t : Bool) : Prop := t = false

/-- Even if all intellectual love is eternal, every passion occurrence
presupposes an enduring body, and every registered passive love is
non-eternal, there can be a third love category. The implication in
V.34c still needs an exhaustiveness premise or a stronger argument
excluding that category. -/
theorem v34cTemporalPassivityDoesNotSupplyExhaustiveness :
    (∀ x, intel34 x → eternal34 x) ∧
    (∀ x t, occurs34 x t → body34 t) ∧
    (∀ x, passive34 x → ∃ t, occurs34 x t) ∧
    (∀ x, passive34 x → ¬ eternal34 x) ∧
    ∃ x, eternal34 x ∧ ¬ intel34 x ∧ ¬ passive34 x := by
  refine ⟨fun _ h => Or.inl h,fun _ _ h => h.2,fun _ p => ⟨false,p,rfl⟩,?_,?_⟩
  · intro x p e
    rcases e with h | h
    · exact (by decide : (1 : Fin 3) ≠ 0) (p.symm.trans h)
    · exact (by decide : (1 : Fin 3) ≠ 2) (p.symm.trans h)
  · exact ⟨2,Or.inr rfl,by decide,by decide⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v34cTemporalPassivityDoesNotSupplyExhaustiveness
