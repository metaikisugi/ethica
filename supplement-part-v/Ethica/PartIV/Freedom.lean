import Ethica.PartIV.TemporalReason

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : Vocabulary A} {C : ConatusVocabulary A}

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W}
variable {J : ImaginationVocabulary Q} {E : AffectiveRecall J} {D : AssociatedPower E}
variable {A : EthicaPartIII.Vocabulary T.val.val} {C : ConatusVocabulary A}
variable (U : AgencyBridges T.val.val A) (X : ActiveAffectBridges D U C)

include X in
theorem IV68 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (h : S.val.val.Thing)
    (human : T.val.val.human h) (actual : S.val.val.Exists h)
    (conceptOfGood conceptOfBad : Prop)
    (onlyAdequateInThisCounterfactual :
      ∀ i, T.val.val.perceivesOccurrenceIdea h i → T.val.val.AdequateIdea i)
    (representBad : conceptOfBad → ∃ (e : S.val.val.Thing) (t : S.val.val.Time) (i : S.val.val.Idea),
      T.val.val.perceivesOccurrenceIdea h i ∧ U.causedThroughIdea h i e ∧ D.Harm h e t)
    (correlative : conceptOfGood → conceptOfBad) :
    ¬ conceptOfGood ∧ ¬ conceptOfBad := by
  have noBad (bad : conceptOfBad) : False := by
    obtain ⟨e,t,i,seen,origin,harm⟩ := representBad bad
    exact IV64c S T U H B P X h e t i human actual seen origin onlyAdequateInThisCounterfactual harm
  exact ⟨fun good => noBad (correlative good),noBad⟩

end Extended

structure Hazard (M : EthicaPartI) where
  fear : M.Thing → M.Thing → M.Time → Nat
  blindBoldness : M.Thing → M.Thing → M.Time → Nat
  withdrawControlledBy : M.Thing → M.Thing → M.Time → Nat → Prop
  faceControlledBy : M.Thing → M.Thing → M.Time → Nat → Prop
  b69WithdrawalThreshold : ∀ h x t rank, withdrawControlledBy h x t rank ↔ blindBoldness h x t < rank
  b69FacingThreshold : ∀ h x t rank, faceControlledBy h x t rank ↔ fear h x t < rank

theorem IV69 (H : Hazard M) (h danger : M.Thing) (t : M.Time)
    (sameScaleAtSameDanger : H.fear h danger t = H.blindBoldness h danger t) :
    ∀ rank, H.withdrawControlledBy h danger t rank ↔ H.faceControlledBy h danger t rank := by
  intro rank
  rw [H.b69WithdrawalThreshold h danger t rank,H.b69FacingThreshold h danger t rank,sameScaleAtSameDanger]

theorem IV69c (H : Hazard M) (h danger : M.Thing) (t : M.Time)
    (same : H.fear h danger t = H.blindBoldness h danger t) :
    ∃ rank, H.withdrawControlledBy h danger t rank ∧ H.faceControlledBy h danger t rank := by
  have faces := (H.b69FacingThreshold h danger t (H.fear h danger t + 1)).mpr (Nat.lt_succ_self _)
  exact ⟨_, (IV69 H h danger t same _).mpr faces,faces⟩

structure GiftJudgment (M : EthicaPartI) where
  giftAccepted : M.Thing → M.Thing → M.Operation → Prop
  independentJudgment : M.Thing → Prop
  canDeclineWithoutHarm : M.Thing → M.Thing → M.Operation → Prop
  coercesReciprocity : M.Thing → M.Thing → M.Operation → Prop
  necessaryAid : M.Thing → M.Thing → M.Operation → Prop
  intendsDecline : M.Thing → M.Thing → M.Operation → Prop
  intendsAccept : M.Thing → M.Thing → M.Operation → Prop
  b70AvoidConditionalObligation :
    ∀ h k o, independentJudgment h → canDeclineWithoutHarm h k o → coercesReciprocity h k o →
      intendsDecline h k o
  b70NeedAllowsAcceptanceWithoutServility :
    ∀ h k o, independentJudgment h → necessaryAid h k o → intendsAccept h k o

theorem IV70 (G : GiftJudgment M) (h k : M.Thing) (o : M.Operation) (ind : G.independentJudgment h) :
    (G.canDeclineWithoutHarm h k o → G.coercesReciprocity h k o → G.intendsDecline h k o) ∧
    (G.necessaryAid h k o → G.intendsAccept h k o) :=
  ⟨G.b70AvoidConditionalObligation h k o ind,G.b70NeedAllowsAcceptanceWithoutServility h k o ind⟩

structure MutualSupport (R : Deliberation M) where
  considersAnotherGood : M.Thing → M.Thing → M.Thing → Prop
  mutualFriendship : M.Thing → M.Thing → Prop
  gratitudeRank : M.Thing → M.Thing → Nat
  b71MutualPracticalConcernSecuresFriendship : ∀ h k x y,
    R.wantsDirectly h x → R.wantsDirectly k y → considersAnotherGood h k x →
    considersAnotherGood k h y → mutualFriendship h k
  b71ReciprocalGoodWillMaximalOnThisScope : ∀ h k r s,
    mutualFriendship h k → gratitudeRank r s ≤ gratitudeRank h k

theorem IV71 (R : Deliberation M) (F : MutualSupport R) (h k x y z q : M.Thing)
    (goodH : R.goodTarget h x) (goodK : R.goodTarget k y)
    (sideH : R.preventsBadAsSideEffect h x z) (sideK : R.preventsBadAsSideEffect k y q)
    (toK : F.considersAnotherGood h k x) (toH : F.considersAnotherGood k h y) :
    F.mutualFriendship h k ∧ ∀ r s, F.gratitudeRank r s ≤ F.gratitudeRank h k := by
  have friends := F.b71MutualPracticalConcernSecuresFriendship h k x y
    (IV63c R h x z goodH sideH).1 (IV63c R k y q goodK sideK).1 toK toH
  exact ⟨friends,fun r s => F.b71ReciprocalGoodWillMaximalOnThisScope h k r s friends⟩

structure CivicFreedom (M : EthicaPartI) where
  badFaith : M.Thing → M.Thing → Prop
  goodFaith : M.Thing → M.Thing → Prop
  universalRuleOfBadFaith : M.Thing → Prop
  realSharedAgreement : M.Thing → Prop
  rationalOption : M.Thing → M.Case → M.Operation → Prop
  b72UniversalizingBadFaithUnderminesAgreement : ∀ h, universalRuleOfBadFaith h → ¬ realSharedAgreement h
  b72NondeceptiveAndAgreedCountsAsFaith : ∀ h e, realSharedAgreement h → ¬ badFaith h e → goodFaith h e

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : Vocabulary A}
variable {C : ConatusVocabulary A}
variable (K : PracticalEssence V C) (B : PracticalBridges V C K) (CB : C.ConatusBridges)

include B CB in
theorem IV72 (F : CivicFreedom S.val.val) (h e p : S.val.val.Thing)
    (actual : S.val.val.Exists h) (human : T.val.val.human h)
    (nongod : ∀ g, S.val.val.God g → h ≠ g) (effort : C.effectOfPersistence h p)
    (act : K.reasonDirects h e ∧ K.livedThroughOwnPower h e ∧ K.preservesThroughOwnPower h e ∧ K.properUtilityBasis h e)
    (shared : F.realSharedAgreement h)
    (universalizes : V.VirtuousPower h e → F.badFaith h e → F.universalRuleOfBadFaith h) :
    ¬ F.badFaith h e ∧ F.goodFaith h e := by
  have virtue := (IV24 S T K B CB h actual nongod e p human effort).mpr act
  have excludes (bad : F.badFaith h e) : False :=
    F.b72UniversalizingBadFaithUnderminesAgreement h (universalizes virtue bad) shared
  exact ⟨excludes,F.b72NondeceptiveAndAgreedCountsAsFaith h e shared excludes⟩

end Extended

def MoreRationallyFree (F : CivicFreedom M) (h : M.Thing) (civil alone : M.Case) : Prop :=
  (∀ o, F.rationalOption h alone o → F.rationalOption h civil o) ∧
    ∃ o, F.rationalOption h civil o ∧ ¬ F.rationalOption h alone o

theorem IV73 (F : CivicFreedom M) (h : M.Thing) (civil alone : M.Case)
    (commonOrder : F.realSharedAgreement h) (keepsAgency : F.realSharedAgreement h →
      ∀ o, F.rationalOption h alone o → F.rationalOption h civil o)
    (cooperativeOpportunity : F.realSharedAgreement h →
      ∃ o, F.rationalOption h civil o ∧ ¬ F.rationalOption h alone o) :
    MoreRationallyFree F h civil alone :=
  ⟨keepsAgency commonOrder,cooperativeOpportunity commonOrder⟩

theorem agreeingInWordsDoesNotCreateCooperation :
    ∃ saysYes sharesAction : Bool → Prop, saysYes true ∧ ¬ sharesAction true :=
  ⟨fun _ => True,fun _ => False,trivial,id⟩

end EthicaPartIV
#print axioms EthicaPartIV.Extended.IV68
#print axioms EthicaPartIV.IV69
#print axioms EthicaPartIV.IV69c
#print axioms EthicaPartIV.IV70
#print axioms EthicaPartIV.IV71
#print axioms EthicaPartIV.Extended.IV72
#print axioms EthicaPartIV.IV73
