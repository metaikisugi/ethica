import Ethica.PartIV.SelfEvaluation

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : Vocabulary A} {C : ConatusVocabulary A}

structure SelfMeasure (M : EthicaPartI) where
  fitsActualPower : M.Thing → Nat
  selfRating : M.Thing → Nat
  eligibleComparison : M.Thing → Prop
  knowsPreservativeBasis : M.Thing → Prop
  knowsActsRationally : M.Thing → Prop
  weaknessRank : M.Thing → Nat
  b56MaximallyMistakenMissesPracticalBasis : ∀ h,
    (∀ k, eligibleComparison k →
      max (selfRating k - fitsActualPower k) (fitsActualPower k - selfRating k) ≤
        max (selfRating h - fitsActualPower h) (fitsActualPower h - selfRating h)) →
    ¬ knowsPreservativeBasis h
  b56LackOfBasisBlocksReflexiveKnowledge : ∀ h, ¬ knowsPreservativeBasis h → ¬ knowsActsRationally h

def SelfMeasure.over (R : SelfMeasure M) (h : M.Thing) := R.selfRating h - R.fitsActualPower h
def SelfMeasure.under (R : SelfMeasure M) (h : M.Thing) := R.fitsActualPower h - R.selfRating h
def SelfMeasure.error (R : SelfMeasure M) (h : M.Thing) := max (R.over h) (R.under h)

theorem IV55 (R : SelfMeasure M) (h : M.Thing)
    (dominates : ∀ k, R.eligibleComparison k → R.over k ≤ R.error h ∧ R.under k ≤ R.error h) :
    ∀ k, R.eligibleComparison k → R.error k ≤ R.error h := by
  intro k comparison
  obtain ⟨over,under⟩ := dominates k comparison
  exact Nat.max_le.mpr ⟨over,under⟩

theorem oppositeDeviationDoesNotBoundAbsoluteError :
    ∃ over under : Bool → Nat, (∀ k, over k ≤ over false) ∧
      max (over false) (under false) < max (over true) (under true) :=
  ⟨fun b => if b then 0 else 3,fun b => if b then 5 else 0,by intro k; cases k <;> decide,by decide⟩

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : Vocabulary A}
variable {C : ConatusVocabulary A}
variable (K : PracticalEssence V C) (P : PracticalBridges V C K) (CB : C.ConatusBridges)

include P CB in
theorem IV56 (R : SelfMeasure S.val.val) (h p : S.val.val.Thing)
    (actual : S.val.val.Exists h) (human : T.val.val.human h)
    (ng : ∀ g, S.val.val.God g → h ≠ g) (effort : C.effectOfPersistence h p)
    (dominates : ∀ k, R.eligibleComparison k → R.over k ≤ R.error h ∧ R.under k ≤ R.error h)
    (reflexive : ∀ e, K.reasonDirects h e → R.knowsActsRationally h)
    (maximal : (∀ e, ¬ V.VirtuousPower h e) →
      ∀ k, R.eligibleComparison k → R.weaknessRank k ≤ R.weaknessRank h) :
    (∀ e, ¬ V.VirtuousPower h e) ∧ ∀ k, R.eligibleComparison k → R.weaknessRank k ≤ R.weaknessRank h := by
  have ignorant := R.b56LackOfBasisBlocksReflexiveKnowledge h
    (R.b56MaximallyMistakenMissesPracticalBasis h (IV55 R h dominates))
  have missing (e : S.val.val.Thing) (virtue : V.VirtuousPower h e) : False := by
    have reason := ((IV24 S T K P CB h actual ng e p human effort).mp virtue).1
    exact ignorant (reflexive e reason)
  exact ⟨missing,maximal missing⟩
end Extended

theorem IV56c (R : SelfMeasure M) (h : M.Thing) (liable : M.Thing → Nat)
    (sameCandidates : ∀ k, R.eligibleComparison k → R.weaknessRank k ≤ R.weaknessRank h)
    (preservesOrder : ∀ k, R.weaknessRank k ≤ R.weaknessRank h → liable k ≤ liable h) :
    ∀ k, R.eligibleComparison k → liable k ≤ liable h :=
  fun k eligible => preservesOrder k (sameCandidates k eligible)

/-- Common baselines, as in IV.18; the strength-to-correctability direction is additional. -/
theorem IV56s (baseline gain inhibition prideRepair dejectionRepair : Int)
    (positive : 0 < gain) (weakens : 0 ≤ inhibition)
    (correction : baseline - inhibition < baseline + gain → prideRepair < dejectionRepair) :
    prideRepair < dejectionRepair :=
  correction (IV18 baseline gain inhibition positive weakens)

structure ApprovalEconomy (M : EthicaPartI) where
  keepsInflatedSelfImage : M.Thing → Prop
  preservesImageInCompany : M.Thing → M.Thing → Prop
  rejectsCompany : M.Thing → M.Thing → Prop
  findsApprovalPleasant : M.Thing → M.Thing → Prop
  acceptsAccurateCorrection : M.Thing → M.Thing → Prop
  honestDeed : M.Thing → M.Operation → Prop
  rationalOrigin : M.Thing → M.Operation → Prop
  anticipatesPraise : M.Thing → M.Operation → Prop
  joyInOwnDeed : M.Thing → M.Operation → Prop
  vainSatisfactionAt : M.Thing → M.Time → Prop
  publicApprovalAt : M.Thing → M.Time → Prop

theorem IV57 (E : ApprovalEconomy M) (h flatterer frank : M.Thing)
    (proud : E.keepsInflatedSelfImage h)
    (flattery : E.preservesImageInCompany h flatterer)
    (frankness : ¬ E.preservesImageInCompany h frank)
    (positive : E.keepsInflatedSelfImage h → E.preservesImageInCompany h flatterer →
      E.findsApprovalPleasant h flatterer)
    (negative : E.keepsInflatedSelfImage h → ¬ E.preservesImageInCompany h frank →
      ¬ E.acceptsAccurateCorrection h frank → E.rejectsCompany h frank)
    (resists : ¬ E.acceptsAccurateCorrection h frank) :
    E.findsApprovalPleasant h flatterer ∧ E.rejectsCompany h frank :=
  ⟨positive proud flattery,negative proud frankness resists⟩

theorem IV58 (E : ApprovalEconomy M) (h : M.Thing) (o : M.Operation)
    (honest : E.honestDeed h o) (judgment : E.rationalOrigin h o) (praise : E.anticipatesPraise h o)
    (joy : E.honestDeed h o → E.rationalOrigin h o → E.anticipatesPraise h o → E.joyInOwnDeed h o) :
    E.joyInOwnDeed h o ∧ E.anticipatesPraise h o ∧ E.rationalOrigin h o :=
  ⟨joy honest judgment praise,praise,judgment⟩

theorem IV58s (E : ApprovalEconomy M) (h : M.Thing) (t : M.Time)
    (soleSupport : E.vainSatisfactionAt h t → E.publicApprovalAt h t)
    (ceased : ¬ E.publicApprovalAt h t) : ¬ E.vainSatisfactionAt h t :=
  fun satisfies => ceased (soleSupport satisfies)

inductive PassionKind | sadness | narrowingJoy | supportingJoy | appetite

structure Replacement (M : EthicaPartI) where
  passionate : M.Thing → M.Operation → PassionKind → M.Time → Prop
  rationalEpisode : M.Thing → M.Operation → M.Time → Prop
  hasIndependentAvailability : M.Thing → M.Operation → M.Time → Prop
  alignsWithRationalEnd : M.Thing → M.Operation → M.Time → Prop
  b59RationalRouteFromAvailability : ∀ h o t,
    hasIndependentAvailability h o t → alignsWithRationalEnd h o t → rationalEpisode h o t
  b59SadnessNotSourceOfOperativePower : ∀ h o t,
    passionate h o .sadness t → hasIndependentAvailability h o t
  b59NarrowingJoyNotSourceOfOperativePower : ∀ h o t,
    passionate h o .narrowingJoy t → hasIndependentAvailability h o t
  b59AdequateJoyPreservesSameOperation : ∀ h o t,
    passionate h o .supportingJoy t → hasIndependentAvailability h o t
  b59RationalAppetiteMayRetainSameOperation : ∀ h o t,
    passionate h o .appetite t → hasIndependentAvailability h o t

theorem IV59 (R : Replacement M) (h : M.Thing) (o : M.Operation) (t : M.Time)
    (kind : PassionKind) (passionate : R.passionate h o kind t) (endOK : R.alignsWithRationalEnd h o t) :
    R.rationalEpisode h o t := by
  apply R.b59RationalRouteFromAvailability h o t _ endOK
  cases kind with
  | sadness => exact R.b59SadnessNotSourceOfOperativePower h o t passionate
  | narrowingJoy => exact R.b59NarrowingJoyNotSourceOfOperativePower h o t passionate
  | supportingJoy => exact R.b59AdequateJoyPreservesSameOperation h o t passionate
  | appetite => exact R.b59RationalAppetiteMayRetainSameOperation h o t passionate

theorem IV59Aliter (R : Replacement M) (h : M.Thing) (o : M.Operation) (t : M.Time)
    (valenceDependsOnOrigin physicalOperationRetained : Prop) (candidate : valenceDependsOnOrigin)
    (physical : physicalOperationRetained)
    (fit : valenceDependsOnOrigin → physicalOperationRetained → R.alignsWithRationalEnd h o t)
    (available : R.hasIndependentAvailability h o t) :
    R.rationalEpisode h o t :=
  R.b59RationalRouteFromAvailability h o t available (fit candidate physical)

theorem rejectingAMotiveNeedNotMakeTheOperationAvailable :
    ∃ passionate available : Bool → Prop, passionate true ∧ ¬ available true :=
  ⟨fun _ => True,fun _ => False,trivial,id⟩

end EthicaPartIV
#print axioms EthicaPartIV.IV55
#print axioms EthicaPartIV.Extended.IV56
#print axioms EthicaPartIV.IV56c
#print axioms EthicaPartIV.IV56s
#print axioms EthicaPartIV.IV57
#print axioms EthicaPartIV.IV58
#print axioms EthicaPartIV.IV58s
#print axioms EthicaPartIV.IV59
#print axioms EthicaPartIV.IV59Aliter
