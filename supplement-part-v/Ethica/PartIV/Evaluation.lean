import Ethica.PartIV.HostilityAndUncertainty

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} {A : EthicaPartIII.Vocabulary N}
variable {V : Vocabulary A}

structure SocialEvaluation (U : BodilyUtility V) where
  exactWorth : M.Thing → Nat
  ascribedWorth : M.Thing → M.Thing → Nat
  affectionBias : M.Thing → M.Thing → Prop
  contemptBias : M.Thing → M.Thing → Prop
  observesPraise : M.Thing → M.Thing → Prop
  pleasedByPraise : M.Thing → M.Thing → Prop
  creditsOwnPraise : M.Thing → M.Thing → Prop
  selfBias : M.Thing → Prop
  selfEstimate : M.Thing → Nat
  pity : M.Thing → M.Thing → M.Thing → Prop
  aidFromReason : M.Thing → M.Thing → Prop
  rationallyLives : M.Thing → Prop
  avoidsPity : M.Thing → M.Thing → Prop
  b48BiasedErrorObstructs : ∀ h x b base,
    ascribedWorth h x ≠ exactWorth x → (affectionBias h x ∨ contemptBias h x) →
    U.bodilyRange b x < U.bodilyRange b base
  b49ApprovalCanBeTakenToHeart : ∀ h k, observesPraise h k → affectionBias k h →
    exactWorth h < ascribedWorth k h → pleasedByPraise h k
  b49InternalizationInflatesSelfAssessment : ∀ h k, observesPraise h k →
    exactWorth h < ascribedWorth k h → pleasedByPraise h k → creditsOwnPraise h k →
    selfBias h ∧ exactWorth h < selfEstimate h
  b50PityDirectlyDiminishes : ∀ h b k episode base, pity h k episode →
    U.bodilyRange b episode < U.bodilyRange b base
  b50RationalAidDoesNotRequirePity : ∀ h k, rationallyLives h → aidFromReason h k
  b50CAvoidsThisPainWithoutAbandoningAid : ∀ h k e,
    rationallyLives h → U.harmsInCapacity h e → aidFromReason h k → avoidsPity h e

variable {U : BodilyUtility V} (R : SocialEvaluation U)

def Overesteem (h x : M.Thing) : Prop :=
  R.affectionBias h x ∧ R.exactWorth x < R.ascribedWorth h x
def Disdain (h x : M.Thing) : Prop :=
  R.contemptBias h x ∧ R.ascribedWorth h x < R.exactWorth x
def Pride (h : M.Thing) : Prop := R.selfBias h ∧ R.exactWorth h < R.selfEstimate h

theorem IV48 (h x b base : M.Thing) :
    (Overesteem R h x ∨ Disdain R h x) → U.harmsInCapacity h x := by
  intro evaluation
  have effect := R.b48BiasedErrorObstructs h x b base
  have weaker : U.bodilyRange b x < U.bodilyRange b base := by
    rcases evaluation with ⟨bias,tooHigh⟩ | ⟨bias,tooLow⟩
    · exact effect (Nat.ne_of_gt tooHigh) (.inl bias)
    · exact effect (Nat.ne_of_lt tooLow) (.inr bias)
  exact (IV38 U h b x base weaker).2.1

theorem IV49 (h k : M.Thing) (praise : Overesteem R k h)
    (seen : R.observesPraise h k) (accepts : R.creditsOwnPraise h k) : Pride R h :=
  R.b49InternalizationInflatesSelfAssessment h k seen praise.2
    (R.b49ApprovalCanBeTakenToHeart h k seen praise.1 praise.2) accepts

theorem IV50 (h k b episode base : M.Thing) (rational : R.rationallyLives h)
    (pity : R.pity h k episode) : U.harmsInCapacity h episode ∧ R.aidFromReason h k :=
  ⟨IV41Sorrow U h b episode base (R.b50PityDirectlyDiminishes h b k episode base pity),
    R.b50RationalAidDoesNotRequirePity h k rational⟩

theorem IV50c (h k b episode base : M.Thing) (rational : R.rationallyLives h)
    (pity : R.pity h k episode) : R.avoidsPity h episode ∧ R.aidFromReason h k := by
  obtain ⟨harm,aids⟩ := IV50 R h k b episode base rational pity
  exact ⟨R.b50CAvoidsThisPainWithoutAbandoningAid h k episode rational harm aids,aids⟩

theorem beingPraisedDoesNotForceAcceptance :
    ∃ sees credits : Bool → Prop, sees true ∧ ¬ credits true :=
  ⟨fun _ => True,fun _ => False,trivial,id⟩

section
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}

structure FavorBridge (D : AssociatedPower E) (A : EthicaPartIII.Vocabulary N) where
  actualGoodDone : M.Thing → M.Thing → Prop
  rationallySeesAsContributor : M.Thing → M.Thing → M.Thing → M.Time → Prop
  arisesFromReasonIn : M.Thing → M.Thing → M.Time → Prop
  meetsReasonHere : M.Thing → M.Thing → M.Time → Prop
  b51SameJoyIsAttributedToBenefactor :
    ∀ h k y e t, actualGoodDone k y → rationallySeesAsContributor h k e t →
      D.Benefit h e t → E.attributesExternally h k e t ∧ arisesFromReasonIn h e t
  b51RationalOriginCompatible : ∀ h e t, arisesFromReasonIn h e t → meetsReasonHere h e t

def Favor (G : FavorBridge D A) (h k y : M.Thing) (t : M.Time) : Prop :=
  G.actualGoodDone k y ∧ D.Loves h k t

theorem IV51 (G : FavorBridge D A) (h k y e : M.Thing) (t : M.Time)
    (did : G.actualGoodDone k y) (sees : G.rationallySeesAsContributor h k e t)
    (joy : D.Benefit h e t) :
    Favor G h k y t ∧ G.arisesFromReasonIn h e t ∧ G.meetsReasonHere h e t := by
  obtain ⟨assigned,origin⟩ := G.b51SameJoyIsAttributedToBenefactor h k y e t did sees joy
  exact ⟨⟨did,⟨e,joy,assigned⟩⟩,origin,G.b51RationalOriginCompatible h e t origin⟩
end

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val}
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}
variable {C : ConatusVocabulary A} (B : C.ConatusBridges)
variable (U : AgencyBridges T.val.val A) (X : ActiveAffectBridges D U C)

include B in
theorem IV51FromActiveJoy (G : FavorBridge D A) (H : HumanEssenceBridges T.val.val)
    (P : MindConstitutionBridges T.val.val) (Z : MindPartBridges T.val.val)
    (h k y : S.val.val.Thing) (t : S.val.val.Time) (hum : T.val.val.human h)
    (actual : S.val.val.Exists h) (nongod : ∀ d, S.val.val.God d → h ≠ d)
    (i : S.val.val.Idea) (seen : T.val.val.perceivesOccurrenceIdea h i)
    (adequate : T.val.val.AdequateIdea i) (did : G.actualGoodDone k y)
    (tiesSame : ∀ e, X.expressesJoyOfUnderstanding h i e t →
      G.rationallySeesAsContributor h k e t) :
    Favor G h k y t ∧ ∃ e, A.Acts h e ∧ G.arisesFromReasonIn h e t := by
  obtain ⟨e,act,profile,joy⟩ :=
    (EthicaPartIII.Extended.III58 S T A U C B X H P Z h t hum actual nongod i seen adequate).1
  have found := IV51 G h k y e t did (tiesSame e profile) joy
  exact ⟨found.1,e,act,found.2.1⟩
theorem IV51Aliter {V : Vocabulary A} {K : PracticalEssence V C}
    (L : Agreement V C) (R : SocialAgreement V C L) (U₀ : Understanding V C K)
    (P₀ : Benevolence L R U₀) (CB : C.ConatusBridges) (G : FavorBridge D A)
    (g h k x z benefactor episode : S.val.val.Thing) (a b : S.val.val.Attribute)
    (t : S.val.val.Time) (hg : S.val.val.God g) (ah : S.val.val.Exists h)
    (mh : S.val.val.Mode h) (ng : ∀ d, S.val.val.God d → h ≠ d)
    (ga : S.val.val.AttributeOf a g) (ha : S.val.val.ofAttribute h a)
    (hh : T.val.val.human h) (hk : T.val.val.human k)
    (rh : R.rationalLives h) (rk : R.rationalLives k) (cmp : ∃ o, L.agrees h z o)
    (good : V.Good h x) (wanted : P₀.wantsForSelf h x) (done : G.actualGoodDone benefactor k)
    (seesSameGood : P₀.wantsForOther h k x → G.rationallySeesAsContributor h benefactor episode t ∧
      D.Benefit h episode t) :
    Favor G h benefactor k t := by
  have transferred := (IV37 S T L R U₀ P₀ CB g h k x z a b hg ah mh ng ga ha hh hk rh rk cmp good wanted).1
  obtain ⟨caused,joy⟩ := seesSameGood transferred
  exact (IV51 G h benefactor k episode t done caused joy).1

end Extended

end EthicaPartIV
#print axioms EthicaPartIV.IV48
#print axioms EthicaPartIV.IV49
#print axioms EthicaPartIV.IV50
#print axioms EthicaPartIV.IV50c
#print axioms EthicaPartIV.IV51
#print axioms EthicaPartIV.Extended.IV51FromActiveJoy
#print axioms EthicaPartIV.Extended.IV51Aliter
