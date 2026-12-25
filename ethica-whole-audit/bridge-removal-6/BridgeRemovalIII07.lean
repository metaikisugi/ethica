import BridgeRemovalIIIIVV
namespace EthicaPartIII.Audit
open EthicaPartI.Audit EthicaPartII.Audit
def sharedEffectAndExtra : ConatusVocabulary witnessVocabulary where
  remainsWithin := resistsWithoutPersistence.remainsWithin
  destroys := resistsWithoutPersistence.destroys
  definitionAffirmsNature := resistsWithoutPersistence.definitionAffirmsNature
  cooccursInBearer := resistsWithoutPersistence.cooccursInBearer
  opposes := resistsWithoutPersistence.opposes
  tendsToPersist _ := True
  effectOfActualEssence := mixedExtended.val.val.EffectFollowsFromNature
  effectOfPersistence x y := mixedExtended.val.val.EffectFollowsFromNature x y ∨ (x = (3 : Nat) ∧ y = (5 : Nat))

theorem iii07WholeConclusionWithoutReverseEffectTransfer :
    let M := mixedExtended.val.val
    let C := sharedEffectAndExtra
    M.Exists (3 : Nat) ∧ (∀ g, M.God g → (3 : Nat) ≠ g) ∧
    (∀ x, M.Exists x → C.definitionAffirmsNature x) ∧
    (∀ x c, C.definitionAffirmsNature x → C.remainsWithin c x → ¬ C.destroys c x) ∧
    (∀ x y b, C.destroys x y → C.cooccursInBearer x y b →
      M.Exists b ∧ C.remainsWithin x b ∧ C.destroys x b) ∧
    (∀ x c, M.Exists x → C.destroys c x → ¬ C.remainsWithin c x → C.Contraries c x →
      C.opposes x c) ∧
    (∀ g a x, M.God g → M.AttributeOf a g → M.expressesAttributeDeterminately x a →
      M.powerAspect g = M.essenceAspect g →
      (∀ c, C.destroys c x → C.opposes x c) → C.tendsToPersist x) ∧
    (∀ x y, M.Exists x → (C.effectOfActualEssence x y ↔ M.EffectFollowsFromNature x y)) ∧
    (∀ x y, M.Exists x → C.tendsToPersist x →
      (∀ w v, M.isCase w → M.isCase v → M.sameDivineOrder w v →
        ∀ op, M.DeterminateIn w x op ↔ M.DeterminateIn v x op) →
      M.EffectFollowsFromNature x y → C.effectOfPersistence x y) ∧
    C.tendsToPersist (3 : Nat) ∧
    C.destroys (4 : Nat) (3 : Nat) ∧ C.opposes (3 : Nat) (4 : Nat) ∧
    (∃ y, C.effectOfActualEssence (3 : Nat) y ∧ C.effectOfPersistence (3 : Nat) y) ∧
    ¬ (C.SameOperativeProfile (3 : Nat) ∧
      ∃ y, C.effectOfActualEssence (3 : Nat) y ∧ C.effectOfPersistence (3 : Nat) y) := by
  refine ⟨trivial,fun g hg equal => (by decide : (3 : Nat) ≠ 0) (equal.trans hg.1.1),
    fun _ _ => trivial,fun _ _ _ no => False.elim no,
    fun _ _ _ _ no => False.elim no,fun _ _ _ d _ _ => d,
    fun _ _ _ _ _ _ _ _ => trivial,fun _ _ _ => Iff.rfl,
    fun _ _ _ _ _ f => Or.inl f,trivial,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_,?_⟩
  · obtain ⟨y,fy⟩ := EthicaPartI.Extended.I36 mixedExtended (3 : Nat) trivial
    exact ⟨y,fy,Or.inl fy⟩
  · intro h
    have bad := (h.1 (5 : Nat)).mpr (Or.inr ⟨rfl,rfl⟩)
    change ((3 : Nat) = 0 ∧ (5 : Nat) ≠ 0) ∨
      ((3 : Nat) ≠ 0 ∧ (5 : Nat) = Nat.succ 3) at bad
    exact (by decide : ¬ (((3 : Nat) = 0 ∧ (5 : Nat) ≠ 0) ∨
      ((3 : Nat) ≠ 0 ∧ (5 : Nat) = Nat.succ 3))) bad
end EthicaPartIII.Audit
#print axioms EthicaPartIII.Audit.iii07WholeConclusionWithoutReverseEffectTransfer
