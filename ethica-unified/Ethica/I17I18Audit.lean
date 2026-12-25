import Ethica.I17I18Proof
import Ethica.I24cI25
import Ethica.I16Model

namespace EthicaPartI.Audit

def controlledByMode : EthicaPartI := { infiniteModes with
  externallyFixesOperation c g := c ≠ (0 : Nat) ∧ g = (0 : Nat)
}

def controlledCore : CoreModel := ⟨controlledByMode,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i17GapEvenWhenI15I16 :
    ∃ S : CoreModel.{0}, S.val.I15Statement ∧ S.val.I16Statement ∧ ¬ S.val.I17Statement := by
  refine ⟨controlledCore,Extended.I15 infiniteExtended,Extended.I16 infiniteExtended,?_⟩
  intro h
  have one : (1 : Nat) ≠ 0 := by decide
  exact (h (0 : Nat) infiniteGod).2 (1 : Nat) one ⟨one,rfl⟩

/-- The operative and obtained coordinates are changed together so that
    the countermodel does not evade either half of A3. -/
def UnexceptedTarget : EthicaTarget Nat Unit → Prop
  | .existence x => x ≠ 1
  | _ => True

def oneModeOutsideIntellectScope : EthicaPartI := { infiniteModes with
  inIntellectScope x := x ≠ (0 : Nat) ∧ x ≠ (1 : Nat)
  causes c target := c = (0 : Nat) ∧ UnexceptedTarget target
  operative _ c _ := c = (0 : Nat)
  obtains _ target := UnexceptedTarget target
}

def oneModeOutsideScopeCore : CoreModel := ⟨oneModeOutsideIntellectScope,by
  have h := infiniteCore
  refine ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,?_,?_,h.a5,h.a6,h.a7⟩
  · constructor
    · intro _ _ _ h; exact h.1.2
    · intro _ _ no yes; exact no ⟨(0 : Nat),⟨rfl,yes⟩,rfl⟩
  · intro _ _ h; exact ⟨h.1,h.1⟩⟩

theorem i18ScopeGapEvenWhenI14I15I16c1 :
    ∃ S : CoreModel.{0}, S.val.I14Statement ∧ S.val.I15Statement ∧
      S.val.I16c1Statement ∧ ¬ S.val.I18Statement := by
  refine ⟨oneModeOutsideScopeCore,Extended.I14 infiniteExtended,Extended.I15 infiniteExtended,?_,?_⟩
  · intro _ hg _ member; exact ⟨hg.1.1,member.2⟩
  · rintro ⟨g,hg,all,_,_⟩
    have gZero : g = (0 : Nat) := hg.1.1
    subst g
    rcases all (1 : Nat) trivial with ⟨eq,_⟩ | ⟨c,_⟩
    · exact Nat.noConfusion eq
    · exact c.2 rfl

/-- Retain all existence causes while narrowing the intellect
    range. I.18 can hold even when the B57 coverage route fails. -/
def causedOutsideIntellect : EthicaPartI := { infiniteModes with
  inIntellectScope x := x ≠ (0 : Nat) ∧ x ≠ (1 : Nat)
}

def causedOutsideIntellectCore : CoreModel :=
  ⟨causedOutsideIntellect,by
    obtain ⟨d1,d2,d3,d5,a1,a2,a3,a4,a5,a6,a7⟩ := infiniteCore
    exact ⟨d1,d2,d3,d5,a1,a2,a3,a4,a5,a6,a7⟩⟩

theorem i18CanHoldWithoutB57Coverage :
    causedOutsideIntellect.I18Statement ∧ causedOutsideIntellect.I16c1Statement ∧
    causedOutsideIntellect.Exists (1 : Nat) ∧ causedOutsideIntellect.InGod (0 : Nat) (1 : Nat) ∧
    ¬ causedOutsideIntellect.inIntellectScope (1 : Nat) := by
  refine ⟨Extended.I18 infiniteExtended,fun _ god _ _ => god.1.1,
    trivial,.inr ⟨by decide,rfl⟩,fun scope => scope.2 rfl⟩

#print axioms i17GapEvenWhenI15I16
#print axioms i18ScopeGapEvenWhenI14I15I16c1
end EthicaPartI.Audit

namespace EthicaPartI.Audit

def identicalInRespects : EthicaPartI := { infiniteModes with
  sameEssenceInComparison _ _ := True
  sameExistenceInComparison _ _ := True
}

def identicalInRespectsCore : CoreModel := ⟨identicalInRespects, by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

/-- Cause and effect are already numerically different. This does not
    force a difference with respect to the two designated coordinates. -/
theorem i17sCauseDoesNotForceDifferenceInBothRespectsFromCore :
    ∃ S : CoreModel.{0}, S.val.I25Statement ∧ ∃ g x,
      g ≠ x ∧ S.val.God g ∧ S.val.Mode x ∧
      S.val.causes g (.essence x) ∧ S.val.causes g (.existence x) ∧
      S.val.sameEssenceInComparison g x ∧ S.val.sameExistenceInComparison g x :=
  ⟨identicalInRespectsCore,Extended.I25 infiniteExtended,
    (0 : Nat),(1 : Nat),(by decide : (0 : Nat) ≠ 1),infiniteGod,
    ⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (1 : Nat) ≠ 0),rfl⟩,rfl,rfl,trivial,trivial⟩

end EthicaPartI.Audit

#print axioms EthicaPartI.Audit.i17sCauseDoesNotForceDifferenceInBothRespectsFromCore
