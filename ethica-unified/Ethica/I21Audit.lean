import Ethica.I21I22Proof
import Ethica.I16Model

namespace EthicaPartI.Audit

def finiteDirectEffect : EthicaPartI := { infiniteModes with
  physicalBody _ := False
  sameNatureInKind _ _ _ := True
  canLimit _ y x := y = (2 : Nat) ∧ x = (1 : Nat)
}

def finiteDirectCore : CoreModel := ⟨finiteDirectEffect,by
  have h := infiniteCore
  exact ⟨h.d1,fun _ _ _ bot => bot.elim,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i21FiniteGapEvenWhenAttributeIsEternal :
    ∃ S : CoreModel.{0}, S.val.I19Statement ∧
      (∀ g a x, S.val.God g → S.val.AttributeOf a g → S.val.followsDirectFromAttribute a x →
        ∀ v, S.val.admissibleDefinitionReading v → S.val.attributeHeldInView v a g →
          S.val.viewConstitutesEffect v a x) ∧ ¬ S.val.I21Statement := by
  refine ⟨finiteDirectCore,Extended.I19 infiniteExtended,fun _ _ _ _ _ _ _ _ _ => trivial,?_⟩
  intro h
  exact (h (0 : Nat) (0 : Nat) (1 : Nat) infiniteGod rfl rfl).1 ()
    ⟨(2 : Nat),(by decide : (2 : Nat) ≠ 1),trivial,rfl,rfl⟩

def timeLimitedDirectEffect : EthicaPartI := { infiniteModes with
  existsAtTime w _ x := w = (false : Bool) ∨ x ≠ (1 : Nat)
}

def timeLimitedDirectCore : CoreModel := ⟨timeLimitedDirectEffect,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i21DurationGapEvenWhenAttributeIsEternalAndUnchanging :
    ∃ S : CoreModel.{0}, S.val.I19Statement ∧ S.val.I20c2Statement ∧
      (∀ g a w t, S.val.God g → S.val.AttributeOf a g → S.val.isCase w →
        S.val.attributeHoldsAtTime w t a g) ∧ ¬ S.val.I21Statement := by
  refine ⟨timeLimitedDirectCore,Extended.I19 infiniteExtended,Extended.I20c2 infiniteExtended,
    fun _ _ _ _ _ _ _ => trivial,?_⟩
  intro h
  exact ((h (0 : Nat) (0 : Nat) (1 : Nat) infiniteGod rfl rfl).2.1 true trivial ()).elim
    Bool.noConfusion (fun e => e rfl)

theorem infiniteModelHasBothAttributeTiers :
    ∃ S : ExtendedModel.{0}, ∃ g a m x,
      S.val.val.God g ∧ S.val.val.AttributeOf a g ∧ S.val.val.Mode m ∧ S.val.val.Mode x ∧
        m ≠ x ∧ S.val.val.ofAttribute m a ∧ S.val.val.followsDirectFromAttribute a m ∧
        S.val.val.followsUnderModification a m x ∧
        S.val.val.StableInfiniteEffect m ∧ S.val.val.StableInfiniteEffect x := by
  have nm : (1 : Nat) ≠ 0 := by decide
  have nx : (2 : Nat) ≠ 0 := by decide
  have ne : (1 : Nat) ≠ 2 := by decide
  have direct := Extended.I21 infiniteExtended (0 : Nat) (1 : Nat) (1 : Nat) infiniteGod rfl rfl
  have indirect := Extended.I22 infiniteExtended (0 : Nat) (1 : Nat) (1 : Nat) (2 : Nat)
    infiniteGod rfl ⟨nm,rfl⟩ direct ⟨rfl,nx,Ne.symm ne⟩
  exact ⟨infiniteExtended,(0 : Nat),(1 : Nat),(1 : Nat),(2 : Nat),infiniteGod,rfl,
    ⟨(0 : Nat),⟨rfl,rfl⟩,nm,rfl⟩,
    ⟨(0 : Nat),⟨rfl,rfl⟩,nx,rfl⟩,ne,⟨nm,rfl⟩,rfl,⟨rfl,nx,Ne.symm ne⟩,direct,indirect⟩

#print axioms i21FiniteGapEvenWhenAttributeIsEternal
#print axioms i21DurationGapEvenWhenAttributeIsEternalAndUnchanging
#print axioms infiniteModelHasBothAttributeTiers
end EthicaPartI.Audit
