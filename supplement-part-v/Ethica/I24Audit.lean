import Ethica.I24Proof
import Ethica.I16Model

namespace EthicaPartI.Audit

def selfCausedMode : EthicaPartI := { infiniteModes with
  essenceInvolvesExistence _ := True
  conceivableNonexistence _ := False
}

def selfCausedModeCore : CoreModel := ⟨selfCausedMode,by
  have h := infiniteCore
  exact ⟨fun _ => ⟨fun _ h => h,fun _ => trivial⟩,
    h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,fun _ h => h.elim⟩⟩

theorem i24GapEvenWhenI06cI15 :
    ∃ S : CoreModel.{0}, S.val.I06cStatement ∧ S.val.I15Statement ∧ ¬ S.val.I24Statement := by
  refine ⟨selfCausedModeCore,Extended.I06cMainRepaired infiniteExtended,
    Extended.I15 infiniteExtended,?_⟩
  intro h
  have one : (1 : Nat) ≠ 0 := by decide
  exact h (0 : Nat) (1 : Nat) infiniteGod one ⟨rfl,one⟩ trivial

/-- These additional earlier results do not classify a self-caused
    mode as a substance. They are all true on this one Core model. -/
theorem i24GapEvenWhenI06cI07I11I14I15 :
    selfCausedMode.I06cStatement ∧ selfCausedMode.I07Statement ∧
    selfCausedMode.I11Statement ∧ selfCausedMode.I14Statement ∧
    selfCausedMode.I15Statement ∧
    selfCausedMode.Mode (1 : Nat) ∧ selfCausedMode.ExistsNecessarily (1 : Nat) ∧
    selfCausedMode.produces (0 : Nat) (1 : Nat) ∧ ¬ selfCausedMode.I24Statement := by
  have ne : (1 : Nat) ≠ 0 := by decide
  refine ⟨Extended.I06cMainRepaired infiniteExtended,fun _ _ => trivial,
    ⟨(0 : Nat),infiniteGod,fun _ _ => trivial⟩,
    Extended.I14 infiniteExtended,Extended.I15 infiniteExtended,?_,
    fun _ _ => trivial,⟨rfl,ne⟩,fun i24 => i24 (0 : Nat) (1 : Nat) infiniteGod ne ⟨rfl,ne⟩ trivial⟩
  exact ⟨(0 : Nat),⟨rfl,rfl⟩,⟨ne,rfl⟩⟩

/-- With the same existence cases and production facts, one may
    instead deny that the mode exists through its essence. In
    particular, global presence in every case is not self-cause. -/
theorem i24ModeNecessaryInCasesButNotSelfCaused :
    infiniteModes.produces (0 : Nat) (1 : Nat) ∧
    infiniteModes.ExistsNecessarily (1 : Nat) ∧
    ¬ infiniteModes.SelfCause (1 : Nat) :=
  ⟨⟨rfl,by decide⟩,fun _ _ => trivial,by change (1 : Nat) ≠ 0; decide⟩

#print axioms i24GapEvenWhenI06cI15
end EthicaPartI.Audit
