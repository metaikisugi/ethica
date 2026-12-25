import Ethica.PartIV.Agreement

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} {A : EthicaPartIII.Vocabulary N}

structure SocialAgreement (V : Vocabulary A) (C : ConatusVocabulary A) (L : Agreement V C) where
  rationalLives : M.Thing → Prop
  naturallyDivergeIn : M.Thing → M.Thing → M.Operation → Prop
  variesToward : M.Thing → M.Thing → M.Time → M.Time → Prop
  loves : M.Thing → M.Thing → Prop
  hasPossession : M.Thing → M.Thing → Prop
  perceivesLoss : M.Thing → M.Thing → Prop
  passionAbout : M.Thing → M.Thing → M.Thing → Prop
  rationalEffectOf : M.Thing → M.Thing → Prop
  lovesInCommon : M.Thing → M.Thing → M.Thing → M.Operation → Prop
  b33ResponseDifferenceInScope :
    ∀ (I : InteractionVariation M) h k x s o, I.response h x s ≠ I.response k x s →
      naturallyDivergeIn h k o
  b33TemporalResponseDifferenceInScope :
    ∀ (I : InteractionVariation M) h x s t, I.response h x s ≠ I.response h x t → variesToward h x s t
  b34PossessionAndLossFixTheOpposingRespect :
    ∀ h k x p o, loves h x → loves k x → hasPossession k x → perceivesLoss h x →
      A.Suffers h p → passionAbout h p x →
      L.badAt h k o
  b34SharedLoveDifferentFromPossession :
    ∀ h k x o, lovesInCommon h k x o → L.shares h k o
  b35RationalLifeIssuesInCommonKindOfGood :
    ∀ h k b, rationalLives h → rationalLives k → N.human h → N.human k →
      ∃ x, V.Good h x ∧ M.ofAttribute x b ∧ rationalEffectOf k x
  b35AgreementTransfersFromSameGoodToItsSource :
    ∀ h k x o, rationalLives h → rationalLives k →
      V.Good h x → rationalEffectOf k x → L.agrees h x o → L.agrees h k o
  b35c1RationalCounterpartMaximizesAgreement :
    ∀ h k x, N.human h → N.human k → rationalLives h → rationalLives k →
      L.agreementDegree h x ≤ L.agreementDegree h k
  b35c2VirtueExtensionImprovesJointAgreement :
    ∀ h k p, rationalLives h → rationalLives k → rationalLives p →
      (V.powerRank h < V.powerRank k) → L.agreementDegree p h ≤ L.agreementDegree p k

section
variable {V : Vocabulary A} {C : ConatusVocabulary A} {L : Agreement V C}
variable (R : SocialAgreement V C L)

theorem IV33 (I : InteractionVariation M) (h k x p q : M.Thing)
    (s t : M.Time) (o : M.Operation) (ph : A.Suffers h p) (pk : A.Suffers k q)
    (hd : h ≠ k) (td : s ≠ t)
    (cross : I.bodilyState h s ≠ I.bodilyState k s)
    (within : I.bodilyState h s ≠ I.bodilyState h t)
    (crossSensitive : I.response h x s = I.response k x s → I.bodilyState h s = I.bodilyState k s)
    (withinSensitive : I.response h x s = I.response h x t → I.bodilyState h s = I.bodilyState h t) :
    (A.Suffers h p ∧ A.Suffers k q ∧ R.naturallyDivergeIn h k o) ∧ R.variesToward h x s t := by
  obtain ⟨dif,change⟩ := I.III51 h k x s t hd td cross within crossSensitive withinSensitive
  exact ⟨⟨ph,pk,R.b33ResponseDifferenceInScope I h k x s o dif.2⟩,
    R.b33TemporalResponseDifferenceInScope I h x s t change.2⟩
end

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : Vocabulary A} {C : ConatusVocabulary A}
variable (L : Agreement V C) (R : SocialAgreement V C L)

theorem IV34 (B : C.ConatusBridges) (h k x p : S.val.val.Thing)
    (o : S.val.val.Operation) (ah : S.val.val.Exists h)
    (pass : A.Suffers h p) (about : R.passionAbout h p x) (lh : R.loves h x) (lk : R.loves k x)
    (has : R.hasPossession k x) (lost : R.perceivesLoss h x) :
    A.Suffers h p ∧ L.oppositeAt h k o :=
  ⟨pass,(IV30 S T L B h k o ah).2 (R.b34PossessionAndLossFixTheOpposingRespect h k x p o lh lk has lost pass about)⟩

theorem IV34s (B : C.ConatusBridges) (h k x p : S.val.val.Thing)
    (sharedRespect scarceRespect : S.val.val.Operation) (ah : S.val.val.Exists h)
    (pass : A.Suffers h p) (about : R.passionAbout h p x) (lh : R.loves h x) (lk : R.loves k x)
    (has : R.hasPossession k x) (lost : R.perceivesLoss h x)
    (common : R.lovesInCommon h k x sharedRespect) :
    ¬ L.badAt h k sharedRespect ∧ L.oppositeAt h k scarceRespect :=
  ⟨(IV30 S T L B h k sharedRespect ah).1 (R.b34SharedLoveDifferentFromPossession h k x sharedRespect common),
    (IV34 S T L R B h k x p scarceRespect ah pass about lh lk has lost).2⟩

theorem IV35 (g h k : S.val.val.Thing) (a b : S.val.val.Attribute)
    (hg : S.val.val.God g) (ah : S.val.val.Exists h) (mh : S.val.val.Mode h)
    (ga : S.val.val.AttributeOf a g) (ha : S.val.val.ofAttribute h a)
    (hh : T.val.val.human h) (hk : T.val.val.human k)
    (rh : R.rationalLives h) (rk : R.rationalLives k) :
    ∃ o, L.agrees h k o := by
  obtain ⟨x,good,xb,effect⟩ := R.b35RationalLifeIssuesInCommonKindOfGood h k b rh rk hh hk
  obtain ⟨o,_,same⟩ := IV31c S T L g h x a b hg ah mh ga ha xb good
  exact ⟨o,R.b35AgreementTransfersFromSameGoodToItsSource h k x o rh rk good effect same⟩

theorem IV35c1 (g h k x : S.val.val.Thing) (a b : S.val.val.Attribute)
    (hg : S.val.val.God g) (ah : S.val.val.Exists h) (mh : S.val.val.Mode h)
    (ga : S.val.val.AttributeOf a g) (ha : S.val.val.ofAttribute h a)
    (hh : T.val.val.human h) (hk : T.val.val.human k)
    (rh : R.rationalLives h) (rk : R.rationalLives k)
    (comparison : ∃ o, L.agrees h x o) :
    L.usefulnessDegree h x ≤ L.usefulnessDegree h k :=
  (IV31cRanks S T L h x k comparison (IV35 S T L R g h k a b hg ah mh ga ha hh hk rh rk)).mp
    (R.b35c1RationalCounterpartMaximizesAgreement h k x hh hk rh rk)

/-- Comparing an increase of the same kind of power requires matched partners.
    The transfer to joint benefit is not a numerical consequence of IV.20. -/
theorem IV35c2 {K : PracticalEssence V C} (P : PracticalBridges V C K) (B : C.ConatusBridges)
    (h k p : S.val.val.Thing) (ah : S.val.val.Exists h) (ng : ∀ g, S.val.val.God g → h ≠ g)
    (rh : R.rationalLives h) (rk : R.rationalLives k) (rp : R.rationalLives p)
    (gain : K.preservativeCapacity h < K.preservativeCapacity k)
    (rankAligned : K.virtueDegree h < K.virtueDegree k → V.powerRank h < V.powerRank k)
    (ahp : ∃ o, L.agrees p h o) (akp : ∃ o, L.agrees p k o) :
    L.usefulnessDegree p h ≤ L.usefulnessDegree p k := by
  have strict := (IV20 S T K P B h ah ng k).2.1 gain
  exact (IV31cRanks S T L p h k ahp akp).mp
    (R.b35c2VirtueExtensionImprovesJointAgreement h k p rh rk rp (rankAligned strict))

end Extended

/-- Difference is not opposition: two unequal responses may favor the same direction. -/
theorem unequalResponsesNeedNotBeOpposed :
    ∃ first second : Int, first ≠ second ∧ 0 < first ∧ 0 < second :=
  ⟨1,2,by decide,by decide,by decide⟩

end EthicaPartIV
#print axioms EthicaPartIV.IV33
#print axioms EthicaPartIV.Extended.IV34
#print axioms EthicaPartIV.Extended.IV34s
#print axioms EthicaPartIV.Extended.IV35
#print axioms EthicaPartIV.Extended.IV35c1
#print axioms EthicaPartIV.Extended.IV35c2
