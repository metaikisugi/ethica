import Ethica.I21Audit
import Ethica.I26I27Audit
import Ethica.I34ToI36Audit
import Ethica.I32I33Audit
namespace EthicaPartI.Audit

def timeLimitedIndirect : EthicaPartI :=
  { infiniteModes with existsAtTime w _ x := w = (false : Bool) ∨ x ≠ (2 : Nat) }

def timeLimitedIndirectCore : CoreModel :=
  ⟨timeLimitedIndirect,by
    have h := infiniteCore
    exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i22ExactAfterGrantingI21 :
    ∃ S : CoreModel.{0}, S.val.I21Statement ∧ ¬ S.val.I22Statement := by
  have direct : timeLimitedIndirect.I21Statement := by
    intro g a x god attr follows
    change x = (1 : Nat) at follows
    subst x
    have old := Extended.I21 infiniteExtended g a (1 : Nat) god attr rfl
    exact ⟨old.1,fun _ _ _ => .inr (by decide : (1 : Nat) ≠ 2),old.2.2⟩
  refine ⟨timeLimitedIndirectCore,direct,?_⟩
  intro h
  have bad := h (0 : Nat) (1 : Nat) (1 : Nat) (2 : Nat)
    infiniteGod rfl ⟨by decide,rfl⟩
    (direct (0 : Nat) (1 : Nat) (1 : Nat) infiniteGod rfl rfl) ⟨rfl,(by decide : (2 : Nat) ≠ 0),(by decide : (2 : Nat) ≠ 1)⟩
  exact (bad.2.1 true trivial ()).elim Bool.noConfusion (fun neq => neq rfl)

theorem i26ExactAfterGrantingI25AndI16 :
    ∃ S : CoreModel.{0}, S.val.I25Statement ∧ S.val.I16Statement ∧ ¬ S.val.I26Statement := by
  refine ⟨noDivineDeterminationCore,Extended.I25 infiniteExtended,Extended.I16 infiniteExtended,?_⟩
  rintro ⟨_,_,all,_⟩
  exact all false (1 : Nat) () trivial trivial

theorem i34ExactAfterGrantingI11I16I16c1 :
    ∃ S : CoreModel.{0},
      S.val.I11Statement ∧ S.val.I16Statement ∧ S.val.I16c1Statement ∧ ¬ S.val.I34Statement := by
  refine ⟨disparatePowerCore,Extended.I11 infiniteExtended,Extended.I16 infiniteExtended,
    Extended.I16c1 infiniteExtended,?_⟩
  intro all
  exact Bool.noConfusion (all (0 : Nat) infiniteGod)
theorem i33ExactAfterGrantingI11I14c1I16I29 :
    ∃ S : CoreModel.{0},
      S.val.I11Statement ∧ S.val.I14c1Statement ∧
      S.val.I16Statement ∧ S.val.I29Statement ∧ ¬ S.val.I33Statement := by
  refine ⟨distinctOrdersCore,?_,?_,Extended.I16 infiniteExtended,?_,?_⟩
  · exact ⟨(0 : Nat),infiniteGod,fun _ _ => .inr (by decide : (0 : Nat) ≠ 1)⟩
  · exact ⟨(0 : Nat),.inr (by decide : (0 : Nat) ≠ 1),infiniteGod,fun _ _ hs => hs.1⟩
  · refine ⟨(0 : Nat),infiniteGod,?_⟩
    intro x _ w v _ _ same
    have eq : w = v := same
    subst v
    exact ⟨Iff.rfl,fun _ => ⟨Iff.rfl,fun _ h => h.2 trivial⟩⟩
  · rintro ⟨_,_,h⟩
    exact Bool.noConfusion (h false true trivial trivial).1
end EthicaPartI.Audit

#print axioms EthicaPartI.Audit.i22ExactAfterGrantingI21
#print axioms EthicaPartI.Audit.i26ExactAfterGrantingI25AndI16
#print axioms EthicaPartI.Audit.i27OperativityGapEvenWhenI26
#print axioms EthicaPartI.Audit.i34ExactAfterGrantingI11I16I16c1
#print axioms EthicaPartI.Audit.i35GapEvenWhenPowerIsEssence

#print axioms EthicaPartI.Audit.i33ExactAfterGrantingI11I14c1I16I29
