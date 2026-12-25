import Ethica.I23Proof
import Ethica.I16Model

namespace EthicaPartI.Audit

/-- A single direct root 1 and a disjoint, strictly increasing chain
    when read toward predecessors: 2 <- 3 <- 4 <- ... . -/
def endlessGrounding : EthicaPartI := { infiniteModes with
  followsUnderModification _ p x := (2 : Nat) ≤ x ∧ p = Nat.succ x
}

def endlessGroundingCore : CoreModel := ⟨endlessGrounding,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

private theorem chainStable (x : Nat) : endlessGrounding.StableInfiniteEffect x :=
  ⟨fun _ ⟨_,_,no,_⟩ => no,fun _ _ _ => trivial,fun _ _ => trivial⟩

private theorem chainLocalSources (x : Nat) (n : x ≠ 0) :
    endlessGrounding.followsDirectFromAttribute (1 : Nat) x ∨
      ∃ p, endlessGrounding.InfiniteModePredecessor (1 : Nat) p x := by
  by_cases first : x = 1
  · exact .inl first
  · exact .inr ⟨Nat.succ x,⟨Nat.succ_ne_zero _,rfl⟩,
      chainStable (Nat.succ x),by omega,rfl⟩

theorem i23NoRootEvenWithI21I22AndLocalSources :
    ∃ S : CoreModel.{0}, S.val.I15Statement ∧ S.val.I19Statement ∧
      S.val.I21Statement ∧ S.val.I22Statement ∧
      (∀ g a x, S.val.God g → S.val.AttributeOf a g → S.val.AttributeEternal a g →
        S.val.ofAttribute x a → S.val.StableInfiniteEffect x →
          S.val.followsDirectFromAttribute a x ∨
            ∃ p, S.val.InfiniteModePredecessor a p x) ∧ ¬ S.val.I23Statement := by
  refine ⟨endlessGroundingCore,Extended.I15 infiniteExtended,Extended.I19 infiniteExtended,
    Extended.I21 infiniteExtended,fun _ _ _ x _ _ _ _ _ => chainStable x,?_,?_⟩
  · intro _ a x _ _ _ assigned _
    have same : a = (1 : Nat) := assigned.2
    exact same.symm ▸ chainLocalSources x assigned.1
  · rintro ⟨_,_,all⟩
    have n : (2 : Nat) ≠ 0 := by decide
    have mode : endlessGrounding.Mode (2 : Nat) :=
      ⟨(0 : Nat),⟨rfl,rfl⟩,n,rfl⟩
    obtain ⟨_,_,_,direct | ⟨r,_,_,root,edge⟩⟩ := all (2 : Nat) mode (chainStable 2)
    · exact (by decide : (2 : Nat) ≠ 1) direct
    · have one : r = (1 : Nat) := root
      have three : r = (3 : Nat) := edge.2
      exact (by decide : (1 : Nat) ≠ 3) (one.symm.trans three)

theorem noWellFoundedGroundingInChain :
    ¬ WellFounded (endlessGrounding.InfiniteModePredecessor (1 : Nat)) := by
  intro well
  have reduce (x : Nat) : 2 ≤ x → False := by
    refine well.induction (C := fun y : Nat => 2 ≤ y → False) x ?_
    intro y induction y2
    exact induction (Nat.succ y)
      ⟨⟨Nat.succ_ne_zero _,rfl⟩,chainStable (Nat.succ y),y2,rfl⟩ (by omega)
  exact reduce 2 (by decide)

#print axioms i23NoRootEvenWithI21I22AndLocalSources
#print axioms noWellFoundedGroundingInChain
end EthicaPartI.Audit
