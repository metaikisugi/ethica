import Ethica.InherenceScope
import Ethica.I16Model

namespace EthicaPartI.Audit

/-- The new general bridge is satisfiable simultaneously with the
existing Part I extension and a genuine non-substantial mode. This
does not assert joint satisfiability of every later-part bridge. -/
theorem existingPartIModelSupportsSharedInherence :
    infiniteExtended.val.val.SubstantialInherenceLaws ∧
    infiniteExtended.val.val.Exists (3 : Nat) ∧
    infiniteExtended.val.val.InGod (0 : Nat) (3 : Nat) ∧
    ¬ infiniteExtended.val.val.Substance (3 : Nat) := by
  refine ⟨⟨(fun _ h => ⟨h,h⟩), (fun _ _ h => ⟨h.2,h.2⟩)⟩,trivial,?_,?_⟩
  · exact .inr ⟨by decide,rfl⟩
  · exact fun sub => (by decide : (3 : Nat) ≠ 0) sub.1

end EthicaPartI.Audit
#print axioms EthicaPartI.Audit.existingPartIModelSupportsSharedInherence
