import Ethica.PartII.TaggedIdeaModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

/-- Two different finite thought examples use the same form of causal
    determination without sharing an immediate causal predecessor. -/
theorem taggedII36OneCausalLawDoesNotMeanOnePredecessor :
    taggedBase.Exists (13 : Nat) ∧ taggedBase.Exists (23 : Nat) ∧
    taggedBase.determinesThis (14 : Nat) (13 : Nat) false ∧
    taggedBase.determinesThis (24 : Nat) (23 : Nat) false ∧
    taggedBase.causes (14 : Nat) (.existence (13 : Nat)) ∧
    taggedBase.causes (24 : Nat) (.existence (23 : Nat)) ∧
    ¬ taggedBase.determinesThis (14 : Nat) (23 : Nat) false := by
  refine ⟨trivial,trivial,.inr ⟨by decide,rfl⟩,.inr ⟨by decide,rfl⟩,
    .inr ⟨by decide,.inl rfl⟩,.inr ⟨by decide,.inl rfl⟩,?_⟩
  rintro (z | ⟨_,z⟩)
  · exact (by decide : (14 : Nat) ≠ 0) z
  · exact (by decide : (14 : Nat) ≠ 24) z

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.taggedII36OneCausalLawDoesNotMeanOnePredecessor

namespace EthicaPartII.Audit
open EthicaPartI.Audit
open EthicaPartI
/-- No premise about adequacy is needed for this modal consequence of
    I.29: it applies to either of the two actual formal modes. -/
theorem ii36CommonModalLawForActualModes
    (S : EthicaPartI.ExtendedModel) (p q : S.val.val.Thing)
    (hp : S.val.val.Exists p) (hq : S.val.val.Exists q)
    (w v : S.val.val.Case) (hw : S.val.val.isCase w) (hv : S.val.val.isCase v)
    (order : S.val.val.sameDivineOrder w v) :
    ∀ z, z = p ∨ z = q →
      (S.val.val.existsIn w z ↔ S.val.val.existsIn v z) ∧
      ∀ o, S.val.val.DeterminateIn w z o ↔ S.val.val.DeterminateIn v z o := by
  obtain ⟨_,_,invariant⟩ := EthicaPartI.Extended.I29 S
  intro z eq
  have hz : S.val.val.Exists z := eq.elim (fun h => h.symm ▸ hp) (fun h => h.symm ▸ hq)
  have inv := invariant z hz w v hw hv order
  exact ⟨inv.1,fun o => (inv.2 o).1⟩
end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.ii36CommonModalLawForActualModes
