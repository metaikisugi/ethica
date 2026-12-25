import Ethica.PartV.AffectStrength

namespace EthicaOriginalLocal

inductive V09Cause where
  | first | second | third
  deriving DecidableEq

inductive V09Episode where
  | sole | narrow | broad
  deriving DecidableEq

/-- Contributions actually attributed and contemplated at a single shared
    time. This weight is not the number of objects considered. -/
def v09Charge : V09Episode → V09Cause → Nat
  | .sole, .first => 12
  | .sole, _ => 0
  | .narrow, .first | .narrow, .second => 6
  | .narrow, .third => 0
  | .broad, .first => 10
  | .broad, .second | .broad, .third => 1

def v09Total (e : V09Episode) : Nat :=
  v09Charge e .first + v09Charge e .second + v09Charge e .third

def v09ThinkingRestriction : V09Episode → Nat
  | .sole => 3
  | .narrow => 2
  | .broad => 1

def v09Passivity := v09ThinkingRestriction
def v09Harm := v09ThinkingRestriction

/-- Actual reduction of this external cause's attribution suffices,
    even though a comparison only of counts does not. Uses the
    executable Part III result, with the same positive base affect. -/
theorem v09III48RequiresSameCauseReduction
    (s t : V09Episode) (c : V09Cause)
    (less : v09Charge t c < v09Charge s c) :
    EthicaPartIII.WeightedAttribution 1 (v09Charge t c) <
      EthicaPartIII.WeightedAttribution 1 (v09Charge s c) :=
  (EthicaPartIII.III48 1 (v09Charge s c) (v09Charge t c) (by decide) less).2

/-- CNR 8625–8638, final conjunct. Grant both the harm and passivity
    conclusions, all narrow causes retained, genuine extra simultaneous
    consideration, and genuine diminution relative to a sole cause.
    The common first cause is already nonsole in both comparisons. -/
theorem v09MoreConsideredCausesNeedNotDiminishEachOldCause :
    v09Total .narrow = 12 ∧ v09Total .broad = 12 ∧
    (∀ c, 0 < v09Charge .narrow c → 0 < v09Charge .broad c) ∧
    v09Charge .narrow .third = 0 ∧ 0 < v09Charge .broad .third ∧
    0 < v09Charge .narrow .second ∧ 0 < v09Charge .broad .second ∧
    v09Harm .broad < v09Harm .narrow ∧ v09Passivity .broad < v09Passivity .narrow ∧
    EthicaPartIII.WeightedAttribution 1 (v09Charge .narrow .first) <
      EthicaPartIII.WeightedAttribution 1 (v09Charge .sole .first) ∧
    EthicaPartIII.WeightedAttribution 1 (v09Charge .broad .first) <
      EthicaPartIII.WeightedAttribution 1 (v09Charge .sole .first) ∧
    12 * 2 < 12 * 3 ∧
    EthicaPartIII.WeightedAttribution 1 (v09Charge .narrow .first) <
      EthicaPartIII.WeightedAttribution 1 (v09Charge .broad .first) := by
  refine ⟨rfl,rfl,?_,rfl,by decide,by decide,by decide,by decide,by decide,
    v09III48RequiresSameCauseReduction .sole .narrow .first (by decide),
    v09III48RequiresSameCauseReduction .sole .broad .first (by decide),
    by decide,by decide⟩
  intro c h
  cases c <;> decide

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v09III48RequiresSameCauseReduction
#print axioms EthicaOriginalLocal.v09MoreConsideredCausesNeedNotDiminishEachOldCause
