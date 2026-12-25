import Ethica.EarlyModel
import Ethica.I08ToI10

namespace EthicaPartI.Audit

/-- A mode has a same-kind limiting relation to the substance without
    becoming a substance. All other coordinates of twoWitness stay fixed. -/
def modeLimiter : EthicaPartI := { twoWitness with
  sameNatureInKind _ _ _ := True
  canLimit _ y x := y = true ∧ x = false
}

def modeLimiterCore : CoreModel := ⟨modeLimiter,by
  have h := twoWitnessCore
  exact ⟨h.d1,fun _ _ _ f => False.elim f,h.d3,h.d5,
    h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i08GapEvenWithActualization :
    ∃ S : CoreModel.{0}, S.val.I05Statement ∧ S.val.I07Statement ∧
      (∀ x, S.val.Substance x → S.val.essenceInvolvesExistence x → S.val.Exists x) ∧
      ¬ S.val.I08Statement := by
  refine ⟨modeLimiterCore,?_,?_,fun _ _ _ => trivial,?_⟩
  · intro _ _ _ _ _ sx sy _ _
    exact sx.1.trans sy.1.symm
  · intro _ sx; exact sx.1
  · intro h
    exact (h false ⟨rfl,rfl⟩).2 () ⟨true,Bool.noConfusion,trivial,rfl,rfl⟩

def dependentAttribute : EthicaPartI := { blank with
  isAttributeOf _ _ := True
  attributeNeeds a b := a ≠ b
}

def dependentAttributeCore : CoreModel := ⟨dependentAttribute,by
  have h := allCoreInBlank
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i10NotCoreValid : ∃ S : CoreModel.{0}, ¬ S.val.I10Statement := by
  refine ⟨dependentAttributeCore,?_⟩
  intro h
  exact h false false ⟨trivial,trivial⟩ trivial ⟨true,Bool.noConfusion,Bool.noConfusion⟩

#print axioms i08GapEvenWithActualization
#print axioms i10NotCoreValid

end EthicaPartI.Audit

namespace EthicaPartI.Audit

theorem noGodInEarlyWitness : ¬ ∃ g, twoWitness.God g := by
  rintro ⟨g,_,⟨f,inj,_⟩,_,_⟩
  have n01 : f 0 ≠ f 1 := fun e => Nat.noConfusion (inj 0 1 e)
  have n02 : f 0 ≠ f 2 := fun e => Nat.noConfusion (inj 0 2 e)
  have n12 : f 1 ≠ f 2 := fun e => (by decide : (1 : Nat) ≠ 2) (inj 1 2 e)
  cases e0 : f 0 <;> cases e1 : f 1 <;> cases e2 : f 2 <;> simp_all

/-- All registered bridges and a genuine distinction between an actual
    substance and mode are compatible with failure of D6 inhabitation. -/
theorem noGodWitnessDespiteAllRegisteredI01ToI10Bridges :
    ∃ S : CoreModel.{0}, PriorBridgeFragment S.val ∧
      (∃ x y : S.val.Thing, x ≠ y ∧ S.val.Exists x ∧
        S.val.Exists y ∧ S.val.Substance x ∧ S.val.Mode y) ∧
      ¬ ∃ g, S.val.God g :=
  ⟨⟨twoWitness,twoWitnessCore⟩,twoWitnessBridges,
    ⟨false,true,Bool.noConfusion,trivial,trivial,⟨rfl,rfl⟩,
      ⟨false,⟨rfl,rfl⟩,rfl,rfl⟩⟩,noGodInEarlyWitness⟩

#print axioms noGodWitnessDespiteAllRegisteredI01ToI10Bridges
end EthicaPartI.Audit
