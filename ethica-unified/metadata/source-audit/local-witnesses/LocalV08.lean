import Ethica.PartV.AffectStrength

namespace EthicaOriginalLocal

/-- Two finite causes share one coordinate of action but differ on a second.
    The coordinates are compared separately, to keep the explanatory aspect fixed. -/
def v08Effort (cause aspect : Bool) : Nat :=
  if aspect then (if cause then 2 else 0) else 3

def v08ActualEssence := v08Effort

def v08Joint (added aspect : Bool) : Nat :=
  if added then max (v08Effort false aspect) (v08Effort true aspect)
  else v08Effort false aspect

/-- The comparison with the subject is fixed (unit baseline); the affect
    follows the external explanatory force exactly, pointwise, not via clipping. -/
def v08Affect (added aspect : Bool) : Nat :=
  (v08Joint added aspect + 1) - 1

/-- CNR 8609–8611: the pointwise III.7 profile identity permits coexistence of
    causes and a genuine extension of activity on another coordinate.
    The specified affect can still have unchanged strength, even granting
    exact transfer of cause-power to effect-power in the compared respect. -/
theorem v08DistinctEffectiveCausesNeedNotIncreasePowerInThisRespect :
    (∀ c a, v08ActualEssence c a = v08Effort c a) ∧
    (∀ c, 0 < v08Effort c false) ∧
    (∀ a, v08Effort false a ≤ v08Joint true a ∧ v08Effort true a ≤ v08Joint true a) ∧
    v08Joint false true < v08Joint true true ∧
    (∀ s a, v08Affect s a = v08Joint s a) ∧
    v08Affect false false = v08Affect true false ∧
    0 < v08Affect false false := by
  refine ⟨fun _ _ => rfl,?_,?_,by decide,fun _ _ => rfl,rfl,by decide⟩
  · intro c
    cases c <;> decide
  · intro a
    cases a <;> decide

/-- If the cited V.A2 comparison concerns the entire effect's same respect
    in both circumstances, no extra monotonicity beyond that identity
    is needed once strict increase of joint explanatory power is proved. -/
theorem v08ExactTransferUsesSameRespectOrder
    (smallForce largeForce smallAffect largeAffect : Nat)
    (sameSmall : smallAffect = smallForce) (sameLarge : largeAffect = largeForce)
    (increase : smallForce < largeForce) : smallAffect < largeAffect := by
  rw [sameSmall, sameLarge]
  exact increase

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v08DistinctEffectiveCausesNeedNotIncreasePowerInThisRespect
#print axioms EthicaOriginalLocal.v08ExactTransferUsesSameRespectOrder
