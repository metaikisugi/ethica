import Ethica.I34ToI36
import Ethica.I16Model

namespace EthicaPartI.Audit

def disparatePower : EthicaPartI := { infiniteModes with powerAspect _ := (true : Bool) }
def disparatePowerCore : CoreModel := ⟨disparatePower,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i34GapEvenWhenDivineExistenceAndAllIntelligibleCauses :
    ∃ S : CoreModel.{0}, S.val.I11Statement ∧ S.val.I16c1Statement ∧ ¬ S.val.I34Statement := by
  refine ⟨disparatePowerCore,Extended.I11 infiniteExtended,Extended.I16c1 infiniteExtended,?_⟩
  intro all
  exact Bool.noConfusion (all (0 : Nat) infiniteGod)

def powerfulButAbsent : EthicaPartI := { infiniteModes with
  existsIn w x := w = (false : Bool) ∨ x ≠ (1 : Nat)
}
def powerfulButAbsentCore : CoreModel := ⟨powerfulButAbsent,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,fun x _ => h.a1 x trivial,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i35GapEvenWhenPowerIsEssence :
    ∃ S : CoreModel.{0}, S.val.I34Statement ∧ ¬ S.val.I35Statement := by
  refine ⟨powerfulButAbsentCore,Extended.I34 infiniteExtended,?_⟩
  intro all
  exact (all (0 : Nat) (1 : Nat) infiniteGod rfl true trivial).elim Bool.noConfusion (fun h => h rfl)

def causedModeWithoutEffects : EthicaPartI := { infiniteModes with followsFromFiniteNature _ _ := False }
def causedModeWithoutEffectsCore : CoreModel := ⟨causedModeWithoutEffects,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i36GapEvenWhenI16I25cI34 :
    ∃ S : CoreModel.{0}, S.val.I16Statement ∧ S.val.I25cStatement ∧ S.val.I34Statement ∧
      ¬ S.val.I36Statement := by
  refine ⟨causedModeWithoutEffectsCore,Extended.I16 infiniteExtended,Extended.I25c infiniteExtended,
    Extended.I34 infiniteExtended,?_⟩
  intro all
  obtain ⟨_,h⟩ := all (1 : Nat) trivial
  exact h.elim (fun divine => Nat.noConfusion divine.1) id

#print axioms i34GapEvenWhenDivineExistenceAndAllIntelligibleCauses
#print axioms i35GapEvenWhenPowerIsEssence
#print axioms i36GapEvenWhenI16I25cI34
end EthicaPartI.Audit
