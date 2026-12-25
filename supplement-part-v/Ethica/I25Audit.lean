import Ethica.I24cI25
import Ethica.I16Model

namespace EthicaPartI.Audit

def IsExistenceTarget : EthicaTarget Nat Unit → Prop
  | .existence _ => True
  | _ => False

def onlyExistenceCaused : EthicaPartI := { infiniteModes with
  causes c t := c = (0 : Nat) ∧ IsExistenceTarget t
  obtains _ t := IsExistenceTarget t
}

def onlyExistenceCore : CoreModel := ⟨onlyExistenceCaused,by
  have h := infiniteCore
  refine ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,?_,?_,h.a5,h.a6,h.a7⟩
  · exact ⟨fun _ _ _ given => given.1.2,
      fun _ _ no obtains => no ⟨(0 : Nat),⟨rfl,obtains⟩,rfl⟩⟩
  · intro _ _ cause; exact ⟨cause.1,cause.1⟩⟩

theorem i25EssenceCauseGapEvenWhenI15I16c1 :
    ∃ S : CoreModel.{0}, S.val.I15Statement ∧ S.val.I16c1Statement ∧ ¬ S.val.I25Statement := by
  refine ⟨onlyExistenceCore,Extended.I15 infiniteExtended,fun _ hg _ _ => ⟨hg.1.1,trivial⟩,?_⟩
  rintro ⟨g,hg,all⟩
  have z : g = (0 : Nat) := hg.1.1
  subst g
  have one : (1 : Nat) ≠ 0 := by decide
  exact (all (1 : Nat) trivial one).2.2

theorem i24cConservationGapEvenWhenI24 :
    ∃ S : CoreModel.{0}, S.val.I24Statement ∧ ¬ S.val.I24cStatement := by
  refine ⟨onlyExistenceCore,Extended.I24 infiniteExtended,?_⟩
  intro all
  have one : (1 : Nat) ≠ 0 := by decide
  exact (all (0 : Nat) (1 : Nat) infiniteGod one trivial ⟨rfl,one⟩).2.2.2.2

def IsExistenceOrDuration : EthicaTarget Nat Unit → Prop
  | .existence _ | .duration _ => True
  | _ => False

def existenceAndDurationCaused : EthicaPartI := { infiniteModes with
  causes c t := c = (0 : Nat) ∧ IsExistenceOrDuration t
  obtains _ t := IsExistenceOrDuration t
}

def existenceAndDurationCore : CoreModel := ⟨existenceAndDurationCaused,by
  have h := infiniteCore
  refine ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,?_,?_,h.a5,h.a6,h.a7⟩
  · exact ⟨fun _ _ _ given => given.1.2,
      fun _ _ no obtains => no ⟨(0 : Nat),⟨rfl,obtains⟩,rfl⟩⟩
  · intro _ _ cause; exact ⟨cause.1,cause.1⟩⟩

/-- The same divine bearer produces, conserves and causes duration.
    Even I.16's full natural consequence and the existence-cause
    corollary do not yield causation at the essence target. -/
theorem i25GapEvenWithConservationAndNaturalConsequence :
    existenceAndDurationCaused.I15Statement ∧ existenceAndDurationCaused.I16Statement ∧
    existenceAndDurationCaused.I16c1Statement ∧ existenceAndDurationCaused.I24cStatement ∧
    existenceAndDurationCaused.through (1 : Nat) (0 : Nat) ∧
    ¬ existenceAndDurationCaused.I25Statement := by
  refine ⟨Extended.I15 infiniteExtended,Extended.I16 infiniteExtended,
    fun _ god _ _ => ⟨god.1.1,trivial⟩,?_,⟨by decide,rfl⟩,?_⟩
  · intro _ _ god _ _ _
    exact ⟨⟨god.1.1,trivial⟩,id,god.1.1,⟨god.1.1,trivial⟩⟩
  · rintro ⟨g,god,all⟩
    have zero : g = (0 : Nat) := god.1.1
    subst g
    exact (all (1 : Nat) trivial (by change (1 : Nat) ≠ 0; decide)).2.2

/-- In both Core interpretations the same thing at the same two
    endpoints is conserved. Adding duration causation changes
    that target only, not production, conception or essence cause. -/
theorem i24cI25SeparateTargetsInPairedModels :
    onlyExistenceCaused.produces (0 : Nat) (1 : Nat) ∧
    onlyExistenceCaused.ultimateConserves (0 : Nat) (1 : Nat) ∧
    ¬ onlyExistenceCaused.causes (0 : Nat) (.duration (1 : Nat)) ∧
    existenceAndDurationCaused.produces (0 : Nat) (1 : Nat) ∧
    existenceAndDurationCaused.ultimateConserves (0 : Nat) (1 : Nat) ∧
    existenceAndDurationCaused.causes (0 : Nat) (.duration (1 : Nat)) ∧
    ¬ existenceAndDurationCaused.causes (0 : Nat) (.essence (1 : Nat)) :=
  ⟨⟨rfl,by decide⟩,rfl,And.right,⟨rfl,by decide⟩,rfl,⟨rfl,trivial⟩,And.right⟩

#print axioms i25EssenceCauseGapEvenWhenI15I16c1
#print axioms i24cConservationGapEvenWhenI24
end EthicaPartI.Audit
