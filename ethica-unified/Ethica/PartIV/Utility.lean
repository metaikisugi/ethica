import Ethica.PartIV.CommonGood

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} {A : EthicaPartIII.Vocabulary N}
variable {V : Vocabulary A} {C : ConatusVocabulary A} {K : PracticalEssence V C}

structure Benevolence (L : Agreement V C) (R : SocialAgreement V C L) (U : Understanding V C K) where
  wantsForSelf : M.Thing → M.Thing → Prop
  wantsForOther : M.Thing → M.Thing → M.Thing → Prop
  divineKnowledgeDegree : M.Thing → M.Idea → Nat
  benevolentDesireDegree : M.Thing → M.Thing → M.Thing → M.Idea → Nat
  motivation : MotivationScale
  b37RationalPartnerBenefitExtendsSameGood :
    ∀ h k x z, R.rationalLives h → R.rationalLives k → wantsForSelf h x →
      U.contributesToUnderstanding h x → L.usefulnessDegree h z ≤ L.usefulnessDegree h k →
      wantsForOther h k x
  b37StrengthIsSameEpisodesResponse :
    ∀ h k x i, wantsForOther h k x →
      benevolentDesireDegree h k x i = motivation.desireScale .joy (divineKnowledgeDegree h i)

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : Vocabulary A}
variable {C : ConatusVocabulary A} {K : PracticalEssence V C}
variable (L : Agreement V C) (R : SocialAgreement V C L)
variable (U : Understanding V C K) (E : Benevolence L R U)

theorem IV37 (B : C.ConatusBridges) (g h k x z : S.val.val.Thing) (a b : S.val.val.Attribute)
    (hg : S.val.val.God g) (ah : S.val.val.Exists h) (mh : S.val.val.Mode h)
    (ng : ∀ deity, S.val.val.God deity → h ≠ deity)
    (ga : S.val.val.AttributeOf a g) (ha : S.val.val.ofAttribute h a)
    (hh : T.val.val.human h) (hk : T.val.val.human k)
    (rh : R.rationalLives h) (rk : R.rationalLives k) (cmp : ∃ o, L.agrees h z o)
    (good : V.Good h x) (wants : E.wantsForSelf h x) :
    E.wantsForOther h k x ∧
      ∀ i j, E.divineKnowledgeDegree h i < E.divineKnowledgeDegree h j →
        E.benevolentDesireDegree h k x i < E.benevolentDesireDegree h k x j := by
  have ranked := IV35c1 S T L R g h k z a b hg ah mh ga ha hh hk rh rk cmp
  have contributes := (IV27 S T U B h x ah ng).1 good
  have extendsGood := E.b37RationalPartnerBenefitExtendsSameGood h k x z rh rk wants contributes ranked
  refine ⟨extendsGood,fun i j order => ?_⟩
  rw [E.b37StrengthIsSameEpisodesResponse h k x i extendsGood,
      E.b37StrengthIsSameEpisodesResponse h k x j extendsGood]
  exact III37 E.motivation .joy _ _ order
end Extended

section
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {F : AffectiveRecall J} {D : AssociatedPower F} {Y : PreservationImages D}
variable {B : ConductBridges Y} {R : AffectionContent W} {I : ImitationBridges D R}

/-- Imitated love supplies stability, not by itself an aim to share. -/
theorem IV37Aliter (T : ReciprocityBridges B I)
    (h k x : M.Thing) (t : M.Time) (M₀ : MotivationScale) (low high : Nat)
    (neutral : I.noPriorAffectToward h k t) (original : T.earlierSupport h x .loves M.actualCase)
    (observed : T.imaginesStance h k x .loves t) (extra : T.StrictlyMoreStable h k x .loves)
    (jointGood aimsToShare : Prop) (canShare : jointGood)
    (sharedAim : Stance.Holds D .loves h x t → T.StrictlyMoreStable h k x .loves → jointGood → aimsToShare)
    (enjoysMore : low < high) :
    aimsToShare ∧ M₀.desireScale .love low < M₀.desireScale .love high := by
  obtain ⟨loves,_,_⟩ := T.III31 h k x t .loves neutral original observed extra
  exact ⟨sharedAim loves extra canShare,III37 M₀ .love low high enjoysMore⟩
end

structure BodilyUtility (V : Vocabulary A) where
  perceptualRange : M.Thing → M.Thing → Nat
  bodilyRange : M.Thing → M.Thing → Nat
  benefitsInCapacity : M.Thing → M.Thing → Prop
  harmsInCapacity : M.Thing → M.Thing → Prop
  benefitRank : M.Thing → M.Thing → Nat
  maintainsForm : M.Thing → M.Thing → Prop
  replacesForm : M.Thing → M.Thing → Prop
  physiologicalContinuity : M.Thing → M.Thing → Prop
  b38ResponseRangeGivesPerceptualRange : ∀ h n x y, bodilyRange n x < bodilyRange n y →
    perceptualRange h x < perceptualRange h y
  b38BetterPerceptionGivesBenefitHere : ∀ h x y, perceptualRange h x < perceptualRange h y →
    benefitsInCapacity h y ∧ harmsInCapacity h x ∧ benefitRank h x < benefitRank h y
  b39PreservedFormHasBroaderRange : ∀ b baseline retained, maintainsForm b retained →
    bodilyRange b baseline < bodilyRange b retained
  b39ReplacedFormHasNarrowerRange : ∀ b baseline replaced, replacesForm b replaced →
    bodilyRange b replaced < bodilyRange b baseline

/-- One fixed bearer, and explicitly a matched comparator. -/
theorem IV38 (U : BodilyUtility V) (h b x y : M.Thing)
    (greater : U.bodilyRange b x < U.bodilyRange b y) :
    U.benefitsInCapacity h y ∧ U.harmsInCapacity h x ∧ U.benefitRank h x < U.benefitRank h y :=
  U.b38BetterPerceptionGivesBenefitHere h x y (U.b38ResponseRangeGivesPerceptualRange h b x y greater)

theorem IV39 (U : BodilyUtility V) (h b baseline retained replaced : M.Thing)
    (keep : U.maintainsForm b retained) (lose : U.replacesForm b replaced) :
    U.benefitsInCapacity h retained ∧ U.harmsInCapacity h replaced :=
  ⟨(IV38 U h b baseline retained (U.b39PreservedFormHasBroaderRange b baseline retained keep)).1,
    (IV38 U h b replaced baseline (U.b39ReplacedFormHasNarrowerRange b baseline replaced lose)).2.1⟩

theorem IV40 (civicBenefit civicHarm concord discord rationalEnable obstruct : Prop)
    (concordEnables : concord → rationalEnable) (discordBlocks : discord → obstruct)
    (enablingIsUseful : rationalEnable → civicBenefit) (blockingIsHarmful : obstruct → civicHarm) :
    (concord → civicBenefit) ∧ (discord → civicHarm) :=
  ⟨fun h => enablingIsUseful (concordEnables h),fun h => blockingIsHarmful (discordBlocks h)⟩

theorem IV41Sorrow (U : BodilyUtility V) (h b weaker base : M.Thing)
    (sorrow : U.bodilyRange b weaker < U.bodilyRange b base) : U.harmsInCapacity h weaker :=
  (IV38 U h b weaker base sorrow).2.1

theorem IV41 (U : BodilyUtility V) (h b weaker base stronger : M.Thing)
    (joy : U.bodilyRange b base < U.bodilyRange b stronger)
    (sorrow : U.bodilyRange b weaker < U.bodilyRange b base) :
    U.benefitsInCapacity h stronger ∧ U.harmsInCapacity h weaker :=
  ⟨(IV38 U h b base stronger joy).1,IV41Sorrow U h b weaker base sorrow⟩

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : Vocabulary A}

theorem IV38WithPerception (H : HumanEssenceBridges T.val.val)
    (B : MindConstitutionBridges T.val.val) (P : MindPartBridges T.val.val)
    (F : FiniteIdeaBridges T.val.val) (O : ObjectOccurrenceBridges T.val.val)
    (D : MindBodyBridges T.val.val) (W : BodyMotion T.val.val)
    (Q : HumanBodyVocabulary W) (L : SixBodyPostulates Q) (K : PerceptionBridges Q)
    (U : BodilyUtility V) (g h x y : S.val.val.Thing)
    (hg : S.val.val.God g) (hh : T.val.val.human h) (ah : S.val.val.Exists h)
    (intervention : ∀ b, T.val.val.directMindObject h b → U.bodilyRange b x < U.bodilyRange b y) :
    ∃ b, T.val.val.directMindObject h b ∧
      (∀ o, AffectedInput Q b o ∨ AffectingOutput Q b o →
        PerceivesBodilyOperation (N := T.val.val) h b o) ∧
      U.benefitsInCapacity h y ∧ U.harmsInCapacity h x ∧ U.benefitRank h x < U.benefitRank h y := by
  obtain ⟨b,_,direct,coverage,_,_⟩ :=
    EthicaPartII.Extended.II14 S T H B P F O D W Q L K h g hh ah hg
  exact ⟨b,direct,coverage,IV38 U h b x y (intervention b direct)⟩
end Extended

theorem agreementOfBehaviorNeedNotGiveRationalAgency :
    ∃ concord reason : Bool → Prop, concord true ∧ ¬ reason true :=
  ⟨fun _ => True,fun _ => False,trivial,id⟩

theorem commonAccessDoesNotForceBenevolence :
    ∃ available wantsForOther : Bool → Bool → Prop,
      available false true ∧ ¬ wantsForOther false true :=
  ⟨fun _ _ => True,fun _ _ => False,trivial,id⟩

end EthicaPartIV
#print axioms EthicaPartIV.Extended.IV37
#print axioms EthicaPartIV.IV37Aliter
#print axioms EthicaPartIV.IV38
#print axioms EthicaPartIV.IV39
#print axioms EthicaPartIV.IV40
#print axioms EthicaPartIV.IV41
#print axioms EthicaPartIV.Extended.IV38WithPerception
