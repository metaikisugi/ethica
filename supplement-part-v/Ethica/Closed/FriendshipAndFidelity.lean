import Ethica.Closed.CourageAndGifts

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency)
  (L : EthicaPartIV.Agreement F.V.evaluation F.V.effort)
  (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
  (N : KnowledgeRoutes F.N)

structure GratefulFriendship where
  freeInThisRelation : F.M.Thing → Prop
  comparedPair : F.M.Thing → F.M.Thing → Prop
  mutualFriendship : F.M.Thing → F.M.Thing → Prop
  regardsAsBenefactor : F.M.Thing → F.M.Thing → Prop
  gratitudeThroughBeneficence : F.M.Thing → F.M.Thing → Prop
  gratitudeNoGreater : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → Prop

def MaximalGratitude (C : GratefulFriendship F) (h k : F.M.Thing) : Prop :=
  ∀ p q, C.comparedPair p q → C.gratitudeNoGreater p q h k

structure ReciprocalGratitudeLaws (H : RationalConcernLaws F L U) (C : GratefulFriendship F) where
  mutualConcernAndUsefulnessFormsFriendship :
    ∀ h k x y o, L.agrees h k o → L.agrees k h o → H.wantsOther h k x → H.wantsOther k h y →
      (∀ p r, L.agrees h p r → L.usefulnessDegree h p ≤ L.usefulnessDegree h k) →
      C.mutualFriendship h k
  friendshipIsReciprocal : ∀ h k, C.mutualFriendship h k → C.mutualFriendship k h
  sameConcernIsGratitudeTowardsBenefactor :
    ∀ h k x, C.mutualFriendship h k → C.regardsAsBenefactor h k → H.wantsOther h k x →
      C.gratitudeThroughBeneficence h k
  mutualGratitudeUnderReasonBoundsComparablePairs :
    ∀ h k, C.freeInThisRelation h → C.freeInThisRelation k →
      C.gratitudeThroughBeneficence h k → C.gratitudeThroughBeneficence k h →
      MaximalGratitude F C h k
  oneUnfreePrecludesThisMaximum :
    ∀ h k, C.comparedPair h k → (¬ C.freeInThisRelation h ∨ ¬ C.freeInThisRelation k) →
      ∃ p q, C.comparedPair p q ∧ ¬ C.gratitudeNoGreater p q h k

/-- Excluding pairs containing an unfree member uses the
comparator supplied by the strictness premise, not the example
of mutual gratitude among the two named free people. -/
theorem IV71MaximumAmongComparablePairsRequiresTwoFree
    (H : RationalConcernLaws F L U) (C : GratefulFriendship F)
    (J : ReciprocalGratitudeLaws F L U H C) (p q : F.M.Thing)
    (comparable : C.comparedPair p q) (maximal : MaximalGratitude F C p q) :
    C.freeInThisRelation p ∧ C.freeInThisRelation q := by
  constructor
  · apply Classical.byContradiction
    intro no
    obtain ⟨r,s,inRange,more⟩ := J.oneUnfreePrecludesThisMaximum p q comparable (.inl no)
    exact more (maximal r s inRange)
  · apply Classical.byContradiction
    intro no
    obtain ⟨r,s,inRange,more⟩ := J.oneUnfreePrecludesThisMaximum p q comparable (.inr no)
    exact more (maximal r s inRange)

theorem IV71 (T : F.asAgency.ConstitutionalContext) (R : TruthBridges F.N)
    (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (B : KnowledgeKindBridges F.N N R E) (S : SharedUsefulnessLaws F L)
    (P : RationalAgreementLaws F L N) (D : RationalComparisonLaws F L N P)
    (DV : DerivationBridges F.N) (Q : RationalEffortLaws F DV) (H : RationalConcernLaws F L U)
    (C : GratefulFriendship F) (J : ReciprocalGratitudeLaws F L U H C)
    (g h k x leftGood rightGood leftEffort rightEffort : F.M.Thing)
    (a b : F.M.Attribute) (o : F.M.Operation) (i j : F.M.Idea)
    (w : F.M.Case) (admissible : F.M.isCase w) (n : F.M.FiniteOperativeState w)
    (samePerson : n.val.1 = h) (god : F.M.God g)
    (fh : F.M.FiniteDeterminate h) (fk : F.M.FiniteDeterminate k) (mh : F.M.Mode h)
    (ga : F.M.AttributeOf a g) (ha : F.M.ofAttribute h a) (xb : F.M.ofAttribute x b)
    (fx : F.M.FiniteDeterminate x) (hh : F.N.human h) (hk : F.N.human k)
    (rh : P.directedBy h o i) (rk : P.directedBy k o j) (produced : P.productOf k o x)
    (agreesBack : L.agrees k h o)
    (leftReason : F.V.practical.reasonDirects h leftEffort) (rightReason : F.V.practical.reasonDirects k rightEffort)
    (leftEnd : H.goodIsEndOfEffort h leftGood leftEffort) (rightEnd : H.goodIsEndOfEffort k rightGood rightEffort)
    (leftOwn : H.wantsSelf h leftGood) (rightOwn : H.wantsSelf k rightGood)
    (recognizesRight : C.regardsAsBenefactor h k) (recognizesLeft : C.regardsAsBenefactor k h)
    (leftFree : C.freeInThisRelation h) (rightFree : C.freeInThisRelation k) :
    C.mutualFriendship h k ∧ C.gratitudeThroughBeneficence h k ∧ C.gratitudeThroughBeneficence k h ∧
      MaximalGratitude F C h k ∧
      (∀ p q, C.comparedPair p q → MaximalGratitude F C p q →
        C.freeInThisRelation p ∧ C.freeInThisRelation q) := by
  have same := (F.IV35 L N T R E X B S P g h k x a b o i j w admissible n samePerson god
    fh.1 fk.1 mh ga ha xb fx hh hk rh rk produced).2
  have highest y r agree := F.IV35c1 L N T R E X B S P D g h k x y a b o r i j w
    admissible n samePerson god fh.1 fk.1 mh ga ha xb fx hh hk rh rk produced agree
  have helping1 := (F.IV37 L U T DV Q H g h k leftGood leftEffort o god hh fh
    leftReason same leftEnd leftOwn).1
  have helping2 := (F.IV37 L U T DV Q H g k h rightGood rightEffort o god hk fk
    rightReason agreesBack rightEnd rightOwn).1
  have friendship := J.mutualConcernAndUsefulnessFormsFriendship h k leftGood rightGood o
    same agreesBack helping1 helping2 highest
  have grateful1 := J.sameConcernIsGratitudeTowardsBenefactor h k leftGood friendship recognizesRight helping1
  have grateful2 := J.sameConcernIsGratitudeTowardsBenefactor k h rightGood
    (J.friendshipIsReciprocal h k friendship) recognizesLeft helping2
  refine ⟨friendship,grateful1,grateful2,
    J.mutualGratitudeUnderReasonBoundsComparablePairs h k leftFree rightFree grateful1 grateful2,?_⟩
  exact fun p q comparable maximal =>
    F.IV71MaximumAmongComparablePairsRequiresTwoFree L U H C J p q comparable maximal

structure FidelityScope where
  badFaithAt : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  operatesWithGoodFaith : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  treatsBadFaithAsPrudentForEveryone : F.M.Operation → Prop
  genuineCompact : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  verbalOnly : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  virtueInThisDeceitWouldRecommendItUniversally :
    ∀ h e o, F.V.evaluation.VirtuousPower h e → badFaithAt h e o →
      treatsBadFaithAsPrudentForEveryone o
  universalDeceitMakesSpecificCompactMerelyVerbal :
    ∀ h k o, treatsBadFaithAsPrudentForEveryone o → genuineCompact h k o → verbalOnly h k o
  verbalOnlyIsOppositionAtThisOperation :
    ∀ h k o, verbalOnly h k o → L.oppositeAt h k o
  sharedNondeceptiveActCountsAsFaith :
    ∀ h e k o, genuineCompact h k o → ¬ badFaithAt h e o → operatesWithGoodFaith h e o

theorem IV72 (S : SharedUsefulnessLaws F L) (C : FidelityScope F L)
    (h e k g : F.M.Thing) (i : F.M.Idea) (o : F.M.Operation) (a b : F.M.Attribute)
    (w : F.M.Case) (admissible : F.M.isCase w) (n : F.M.FiniteOperativeState w)
    (samePerson : n.val.1 = h) (god : F.M.God g) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (otherFinite : F.M.FiniteDeterminate k) (mh : F.M.Mode h)
    (ga : F.M.AttributeOf a g) (ha : F.M.ofAttribute h a) (kb : F.M.ofAttribute k b)
    (seen : F.N.perceivesOccurrenceIdea h i) (source : F.agency.causedThroughIdea h i e)
    (adequacy : F.N.AdequateIdea i) (compact : C.genuineCompact h k o) (accord : L.agrees h k o) :
    ¬ C.badFaithAt h e o ∧ C.operatesWithGoodFaith h e o := by
  have practical := (F.IV24FromIdea h e i human finite seen source).mp adequacy
  have virtue := (F.V.IV24 h e finite human).mpr practical
  have good := (F.IV31c L S g h k a b o w admissible n samePerson god finite.1 mh ga ha kb otherFinite).mpr accord
  have noBad : ¬ C.badFaithAt h e o := by
    intro bad
    have rule := C.virtueInThisDeceitWouldRecommendItUniversally h e o virtue bad
    have merely := C.universalDeceitMakesSpecificCompactMerelyVerbal h k o rule compact
    exact L.b31cOppositeNotGoodAtSameRespect h k o (C.verbalOnlyIsOppositionAtThisOperation h k o merely) good
  exact ⟨noBad,C.sharedNondeceptiveActCountsAsFaith h e k o compact noBad⟩

end EthicaClosed.ThroughIVAgency
