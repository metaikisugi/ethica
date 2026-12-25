import BridgeRemovalIIIIVV
import Ethica.PartIV.Freedom

namespace EthicaPartIV.Audit
open EthicaPartI.Audit
/-- The two sides of the quoted affect definitions are present, but the
definitions do not order the two sides against each other. -/
theorem iv55LocalGap :
    let R := differentSidesOfError
    0 < R.over (false : Bool) ∧ 0 < R.under (true : Bool) ∧
    (∀ k, R.eligibleComparison k → R.over k ≤ R.over (false : Bool)) ∧
    ¬ (∀ k, R.eligibleComparison k → R.error k ≤ R.error (false : Bool)) := by
  refine ⟨by decide,by decide,?_,iv55WholeConclusionWithoutOtherDeviationBound.2.2⟩
  intro k _
  cases k <;> decide

def civilNotStrictlyLarger : CivicFreedom finiteAndInfinite where
  badFaith _ _ := False
  goodFaith _ _ := True
  universalRuleOfBadFaith _ := False
  realSharedAgreement _ := True
  rationalOption _ _ _ := True
  b72UniversalizingBadFaithUnderminesAgreement _ impossible := False.elim impossible
  b72NondeceptiveAndAgreedCountsAsFaith _ _ _ _ := trivial

/-- Retain agreement, a (nonempty) set of available rational options, and
  preservation of all solitary options. The textual motivational
  claims are fixed true separately; wanting to join is not more options. -/
theorem iv73LocalGap (motivatedNotByFear rationalSelfPreservation
    seeksCommonUtility wantsCommonRights : Prop)
    (acceptsQuotedConclusions : motivatedNotByFear ∧ rationalSelfPreservation ∧
      seeksCommonUtility ∧ wantsCommonRights) :
    (motivatedNotByFear ∧ rationalSelfPreservation ∧ seeksCommonUtility ∧ wantsCommonRights) ∧
    civilNotStrictlyLarger.realSharedAgreement (3 : Nat) ∧
    civilNotStrictlyLarger.rationalOption (3 : Nat) (false : Bool) () ∧
    (∀ o, civilNotStrictlyLarger.rationalOption (3 : Nat) (false : Bool) o →
      civilNotStrictlyLarger.rationalOption (3 : Nat) (true : Bool) o) ∧
    ¬ MoreRationallyFree civilNotStrictlyLarger (3 : Nat) (true : Bool) (false : Bool) := by
  exact ⟨acceptsQuotedConclusions,trivial,trivial,fun _ h => h,fun h => by
    obtain ⟨_,_,missing⟩ := h.2
    exact missing trivial⟩
end EthicaPartIV.Audit

namespace EthicaPartV.Audit
open EthicaPartI.Audit EthicaPartII.Audit
/-- Keep I.A3 in the shared formal model and grant both the V.31
formal-cause relation and eternity of the source, as well as the love.
What fails is transfer of eternity to the effect, not its existence. -/
theorem v33LocalGap :
    let M := mixedExtended.val.val
    let U := sourceForSameIdea
    let L := groundWithoutInheritance
    M.A3Text ∧
    U.thirdSource (3 : Nat) () () ∧
    L.mindIsFormalCauseQuaEternal (3 : Nat) () ∧
    L.hasEternalGround () ∧
    IntellectuallyLoves L (3 : Nat) (0 : Nat) () ∧
    ¬ L.eternalLoveAspect () := by
  exact ⟨mixedExtended.val.property.a3,trivial,trivial,trivial,
    ⟨trivial,trivial,trivial⟩,id⟩
end EthicaPartV.Audit

#print axioms EthicaPartIV.Audit.iv55LocalGap
#print axioms EthicaPartIV.Audit.iv73LocalGap
#print axioms EthicaPartV.Audit.v33LocalGap
