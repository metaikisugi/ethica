import Ethica.I11Aliter
import Ethica.I16Model

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- CNR 402–409. 'More reality' increases intrinsic power only through
    a separate comparison premise. Absolute infinity of attributes is
    reported separately; an upper bound in a preorder need not be infinite.
    The comparison bridge for D6 is explicit, not derived from I.11. -/
theorem I11sRealityAndIntrinsicExistentialPower (g : S.val.val.Thing)
    (hg : S.val.val.God g) :
    S.val.val.InfiniteAttributeFamily g ∧
      (∀ x, ¬ S.val.val.moreReality x g) ∧
      (∀ x, ¬ S.val.val.morePowerToExist x g) ∧ S.val.val.ExistsNecessarily g := by
  have top := S.property.b11sAbsoluteNatureMaximalInIntrinsicPower g hg
  have necessary : S.val.val.ExistsNecessarily g := by
    classical
    apply Classical.byContradiction
    intro no
    obtain ⟨x,_,nx⟩ := I11AliterTwoNecessaryBearer S
    exact top x (S.property.b11bLackOfNecessityLowersPower x g nx hg no)
  exact ⟨hg.2.1,fun x more => top x (S.property.b11sIntrinsicPowerRespectsReality x g more),
    top,necessary⟩

end Extended

namespace Audit

def moreRealityWithoutMoreIntrinsicPower : EthicaPartI := { infiniteModes with
  moreReality x y := x = (1 : Nat) ∧ y = (0 : Nat)
}

def withoutIntrinsicPowerCore : CoreModel := ⟨moreRealityWithoutMoreIntrinsicPower,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i11sRealityDoesNotForceIntrinsicPowerFromCore :
    ∃ S : CoreModel.{0}, S.val.I07Statement ∧ S.val.I11Statement ∧
      ∃ x y, S.val.moreReality x y ∧ ¬ S.val.morePowerToExist x y :=
  ⟨withoutIntrinsicPowerCore,Extended.I07 infiniteExtended,Extended.I11 infiniteExtended,
    (1 : Nat),(0 : Nat),⟨rfl,rfl⟩,id⟩

end Audit
end EthicaPartI

#print axioms EthicaPartI.Extended.I11sRealityAndIntrinsicExistentialPower
#print axioms EthicaPartI.Audit.i11sRealityDoesNotForceIntrinsicPowerFromCore
