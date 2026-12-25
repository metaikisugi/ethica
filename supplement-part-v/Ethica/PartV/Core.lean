import Ethica.PartIV.Freedom

namespace EthicaPartV
open EthicaPartII EthicaPartIII

variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N}

structure Vocabulary (_ : EthicaPartIV.Vocabulary A) where
  takesPlace : M.Thing → M.Operation → M.Time → Prop
  contraryIn : M.Thing → M.Operation → M.Operation → M.Time → Prop
  later : M.Time → M.Time → Prop
  changeIn : M.Thing → M.Operation → M.Time → M.Time → Prop
  explainedInRespectBy : M.Thing → M.Thing → M.Operation → Prop
  causalCapacity : M.Thing → M.Operation → Nat
  effectCapacityInRespect : M.Thing → M.Operation → Nat
  determinedInRespect : M.Operation → Nat → Nat

namespace Vocabulary
variable {V : EthicaPartIV.Vocabulary A} (R : Vocabulary V)

def Ax1 : Prop :=
  ∀ h p q t, R.takesPlace h p t → R.takesPlace h q t → R.contraryIn h p q t →
    ∃ u, R.later t u ∧ (R.changeIn h p t u ∨ R.changeIn h q t u) ∧ ¬ R.contraryIn h p q u

def Ax2 : Prop :=
  ∀ effect cause aspect, R.explainedInRespectBy effect cause aspect →
    R.effectCapacityInRespect effect aspect = R.determinedInRespect aspect (R.causalCapacity cause aspect)

theorem effectPowerLimitedToSpecifiedExplanatoryRespect (ax : Ax2 R) (e f c : M.Thing) (r : M.Operation)
    (he : R.explainedInRespectBy e c r) (hf : R.explainedInRespectBy f c r) :
    R.effectCapacityInRespect e r = R.effectCapacityInRespect f r :=
  (ax e c r he).trans (ax f c r hf).symm
end Vocabulary

/-- Local example: a change in opposition does not erase both episode tokens. -/
theorem oppositionCanEndWithBothTokensRetained :
    ∃ present : Bool → Bool → Prop, ∃ opposite : Bool → Prop,
      present false false ∧ present true false ∧ opposite false ∧
      present false true ∧ present true true ∧ ¬ opposite true :=
  ⟨fun _ _ => True,fun t => t = false,trivial,trivial,rfl,trivial,trivial,by decide⟩
end EthicaPartV
