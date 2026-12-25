import Ethica.I19I20Proof
import Ethica.I16Model

namespace EthicaPartI.Audit

/-- Necessary existence over possible cases does not ensure that an
    admissible definition reading realizes the existence coordinate. -/
def necessaryWithoutDefinitionalEternity : EthicaPartI := { infiniteModes with
  existsInDefinitionReading _ _ := False
}

def necessityWithoutEternityCore : CoreModel := ⟨necessaryWithoutDefinitionalEternity,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i19GapEvenWhenI07I11 :
    ∃ S : CoreModel.{0}, S.val.I07Statement ∧ S.val.I11Statement ∧ ¬ S.val.I19Statement := by
  refine ⟨necessityWithoutEternityCore,Extended.I07 infiniteExtended,Extended.I11 infiniteExtended,?_⟩
  intro h
  exact (h (0 : Nat) infiniteGod).1 () trivial trivial

def coeternalDistinctAspects : EthicaPartI := { infiniteModes with
  existenceAspect _ := (true : Bool)
}

def distinctAspectsCore : CoreModel := ⟨coeternalDistinctAspects,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

/-- Both semantic coordinates can be eternally true, and every
    attribute can express an eternal essence, without their identity. -/
theorem i20IdentityGapEvenWhenBothEternallyTrue :
    ∃ S : CoreModel.{0}, S.val.I19Statement ∧ S.val.I20c1Statement ∧ ¬ S.val.I20Statement := by
  refine ⟨distinctAspectsCore,Extended.I19 infiniteExtended,?_,?_⟩
  · intro _ _
    exact ⟨fun _ _ _ => trivial,fun _ _ _ => trivial⟩
  · intro h
    exact Bool.noConfusion (h (0 : Nat) infiniteGod)

#print axioms i19GapEvenWhenI07I11
#print axioms i20IdentityGapEvenWhenBothEternallyTrue
end EthicaPartI.Audit
