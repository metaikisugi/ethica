import Ethica.I28Proof
import Ethica.I16Model

namespace EthicaPartI.Audit

def finiteWithoutPredecessor : EthicaPartI := { infiniteModes with
  physicalBody _ := False
  hasDeterminateExistence x := (3 : Nat) ≤ x
  sameNatureInKind _ y x := (3 : Nat) ≤ y ∧ (3 : Nat) ≤ x
  canLimit _ y x := y = Nat.succ x ∧ (3 : Nat) ≤ x
  followsUnderModification _ m x := m = (1 : Nat) ∧ x = (2 : Nat)
}

def finiteWithoutPredecessorCore : CoreModel := ⟨finiteWithoutPredecessor,by
  have h := infiniteCore
  exact ⟨h.d1,fun _ _ _ bot => bot.elim,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

private theorem stableBelowThree (x : Nat) (h : x < 3) :
    finiteWithoutPredecessor.StableInfiniteEffect x := by
  refine ⟨?_,fun _ _ _ => trivial,fun _ _ => trivial⟩
  rintro k ⟨_,_,_,_,big⟩
  exact Nat.not_le_of_lt h big

theorem i28MissingPredecessorEvenWhenI21I22I26 :
    ∃ S : CoreModel.{0}, S.val.I21Statement ∧ S.val.I22Statement ∧
      S.val.I26Statement ∧ ¬ S.val.I28Statement := by
  refine ⟨finiteWithoutPredecessorCore,?_,?_,Extended.I26 infiniteExtended,?_⟩
  · intro _ _ x _ _ direct
    have same : x = (1 : Nat) := direct
    exact same.symm ▸ stableBelowThree 1 (by decide)
  · intro _ _ _ x _ _ _ _ modified
    have same : x = (2 : Nat) := modified.2
    exact same.symm ▸ stableBelowThree 2 (by decide)
  · intro all
    have le33 : 3 ≤ (3 : Nat) := by decide
    have le34 : 3 ≤ (4 : Nat) := by decide
    let n : finiteWithoutPredecessor.FiniteOperativeState false :=
      ⟨((3 : Nat),()),⟨trivial,le33,⟨(),(4 : Nat),(by decide : (4 : Nat) ≠ 3),⟨le34,le33⟩,rfl,le33⟩⟩,trivial⟩
    obtain ⟨chain,start,prev⟩ := all false trivial n
    have zero : (chain 1).val.1 = (0 : Nat) := (prev 0).2.1
    have above : (3 : Nat) ≤ (chain 1).val.1 := (chain 1).2.1.2.1
    exact (Nat.not_le_of_lt (by decide : (0 : Nat) < 3)) (zero ▸ above)

#print axioms i28MissingPredecessorEvenWhenI21I22I26
end EthicaPartI.Audit
