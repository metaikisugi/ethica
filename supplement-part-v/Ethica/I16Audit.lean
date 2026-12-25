import Ethica.I16Model
import Ethica.I11Model

namespace EthicaPartI.Audit

def allAttributesYieldSameMode : EthicaPartI := { twoWitnessNat true with
  inIntellectScope x := x = true
  definitionalConsequence g x := g = false ∧ x = true
  followsFromNature g x := g = false ∧ x = true
}

def sameModeCore : CoreModel := ⟨allAttributesYieldSameMode,by
  have h := twoWitnessNatCore true
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

/-- The coverage half of I.16, and even the complete transfer from
    definition to nature, are compatible with a single consequence. -/
theorem i16CardinalityGapEvenWithCoverage :
    ∃ S : CoreModel.{0}, ∃ g, S.val.God g ∧
      (∀ x, S.val.inIntellectScope x → S.val.definitionalConsequence g x) ∧
      (∀ x, S.val.definitionalConsequence g x → S.val.followsFromNature g x) ∧
      ¬ S.val.I16Statement := by
  refine ⟨sameModeCore,false,twoWitnessNatGod true,fun _ h => ⟨rfl,h⟩,fun _ h => h,?_⟩
  intro result
  obtain ⟨f,injective,modes⟩ := (result false (twoWitnessNatGod true)).2
  have eq := (modes 0).1.trans (modes 1).1.symm
  exact Nat.noConfusion (injective 0 1 eq)

def naturalConsequencesWithoutEfficientCause : EthicaPartI := { infiniteModes with
  causes _ _ := False
  operative _ _ _ := False
  obtains _ _ := False
}

def noEfficientCore : CoreModel := ⟨naturalConsequencesWithoutEfficientCause,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,
    ⟨fun _ _ _ h => h.1,fun _ _ _ h => h⟩,fun _ _ h => h.elim,h.a5,h.a6,h.a7⟩⟩

theorem i16c1GapEvenWhenI16 :
    ∃ S : CoreModel.{0}, S.val.I16Statement ∧ ¬ S.val.I16c1Statement := by
  refine ⟨noEfficientCore,?_,?_⟩
  · intro g hg
    refine ⟨fun _ hx => ⟨hg.1.1,hx⟩,
      fun n => Nat.succ n,fun _ _ h => Nat.succ.inj h,?_⟩
    intro n
    have ne := Nat.succ_ne_zero n
    exact ⟨ne,hg.1.1,ne⟩
  · intro c
    exact c (0 : Nat) infiniteGod (1 : Nat) (by decide : (1 : Nat) ≠ 0)

#print axioms i16CardinalityGapEvenWithCoverage
#print axioms i16c1GapEvenWhenI16
end EthicaPartI.Audit
