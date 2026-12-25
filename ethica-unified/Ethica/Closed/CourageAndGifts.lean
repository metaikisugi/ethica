import Ethica.Closed.FreeLifeAndAdequacy

namespace EthicaClosed.ThroughIIIAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIAgency) (K : F.ConstitutionalContext)
    (A : (F.atConstitution K).AffectionLayer)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) (B : PassionStrengthLaws F K A V P L)
    (D : CounterPassionLaws F K A V P L B)

structure DangerComparison where
  recklessAt : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  fearsAt : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  sameDangerStrength : F.M.Case → F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  equalLevelGivesSameThreshold :
    ∀ w v h a f, sameDangerStrength w v h a f →
      ∀ z, D.affectStronger w h z a ↔ D.affectStronger v h z f

/-- A checked or removed passion has its own opposing stronger
affect. The result identifies no common witness across two cases. -/
theorem IV69CounteraffectInNamedCase
    (w : F.M.Case) (h g a : F.M.Thing) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (entry : B.inCase w h a) (passive : F.layer.affect.Suffers h a)
    (checked : D.checked w h a ∨ D.removed w h a) :
    ∃ x, D.affectOpposite w h x a ∧ D.affectStronger w h x a := by
  obtain ⟨_,_,_,_,_,x,_,_,_,_,_,_,_,_,opp,strong⟩ :=
    F.IV07 K A V P L B D w h a g human finite hg entry passive checked
  exact ⟨x,opp,strong⟩

theorem IV69 (J : DangerComparison F K A V P L B D)
    (w v : F.M.Case) (h g a f danger : F.M.Thing) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (rash : J.recklessAt w h a danger) (fear : J.fearsAt v h f danger)
    (sameLevel : J.sameDangerStrength w v h a f)
    (entryA : B.inCase w h a) (entryF : B.inCase v h f)
    (passA : F.layer.affect.Suffers h a) (passF : F.layer.affect.Suffers h f)
    (checkA : D.checked w h a ∨ D.removed w h a) (checkF : D.checked v h f ∨ D.removed v h f) :
    J.recklessAt w h a danger ∧ J.fearsAt v h f danger ∧
      (∃ x, D.affectOpposite w h x a ∧ D.affectStronger w h x a) ∧
      (∃ y, D.affectOpposite v h y f ∧ D.affectStronger v h y f) ∧
      (∀ z, D.affectStronger w h z a ↔ D.affectStronger v h z f) := by
  exact ⟨rash,fear,
    F.IV69CounteraffectInNamedCase K A V P L B D w h g a human finite hg entryA passA checkA,
    F.IV69CounteraffectInNamedCase K A V P L B D v h g f human finite hg entryF passF checkF,
    J.equalLevelGivesSameThreshold w v h a f sameLevel⟩

structure FortitudeInDanger (J : DangerComparison F K A V P L B D) where
  levelActuallyUsableForBoth : F.M.Case → F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  retreatWithinReason : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  faceWithinReason : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  sameAvailableStrengthSupportsTwoRationalOptions :
    ∀ w v h a f danger z, J.recklessAt w h a danger → J.fearsAt v h f danger →
      D.affectStronger w h z a → D.affectStronger v h z f → levelActuallyUsableForBoth w v h danger z →
      retreatWithinReason w h danger z ∧ faceWithinReason v h danger z

theorem IV69c (J : DangerComparison F K A V P L B D)
    (C : FortitudeInDanger F K A V P L B D J)
    (w v : F.M.Case) (h g a f danger z : F.M.Thing) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (rash : J.recklessAt w h a danger) (fear : J.fearsAt v h f danger)
    (sameLevel : J.sameDangerStrength w v h a f)
    (entryA : B.inCase w h a) (entryF : B.inCase v h f)
    (passA : F.layer.affect.Suffers h a) (passF : F.layer.affect.Suffers h f)
    (checkA : D.checked w h a ∨ D.removed w h a) (checkF : D.checked v h f ∨ D.removed v h f)
    (chosenLevel : D.affectStronger w h z a) (usable : C.levelActuallyUsableForBoth w v h danger z) :
    C.retreatWithinReason w h danger z ∧ C.faceWithinReason v h danger z := by
  obtain ⟨rash',fear',_,_,threshold⟩ := F.IV69 K A V P L B D J w v h g a f danger human finite
    hg rash fear sameLevel entryA entryF passA passF checkA checkF
  exact C.sameAvailableStrengthSupportsTwoRationalOptions w v h a f danger z rash' fear'
    chosenLevel ((threshold z).mp chosenLevel) usable

end EthicaClosed.ThroughIIIAgency

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
  (V : ImaginedFates F A E D P R) (W : EthicaPartIV.Vocabulary F.affect)
  (M : PracticalEssence W F.conatus) (B : PracticalBridges W F.conatus M) (G : ScopedAgencyLaws F.affect)
local notation "Z" => F.asPracticalAgency G W M B

structure NonObligatingAid where
  surroundingPersonLacksUnderstanding : F.M.Thing → F.M.Thing → Prop
  canDeclineCourteously : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  unsolicitedDebtWouldBind : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  tendsToDecline : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  necessaryHelp : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  canAcceptWithoutSurrenderingJudgment : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop

structure FriendlyAidJudgment
    (L : EthicaPartIV.Agreement W F.conatus) (U : Understanding W F.conatus M)
    (H : ThroughIVAgency.RationalConcernLaws Z L U)
    (S : ExpectedGratitude F A E D P R V) (J : NonObligatingAid F) where
  courteousRefusalPreservesIndependentConcern :
    ∀ h k gift loss good t, J.surroundingPersonLacksUnderstanding h k →
      F.Felt A E D k loss t .sadness → S.judgedUngrateful k h gift loss t →
      H.wantsOther h k good → J.unsolicitedDebtWouldBind h k gift t →
      J.canDeclineCourteously h k gift t → J.tendsToDecline h k gift t

theorem IV70 (T : (Z).asAgency.ConstitutionalContext)
    (L : EthicaPartIV.Agreement W F.conatus) (U : Understanding W F.conatus M)
    (DV : DerivationBridges F.N) (Q : ThroughIVAgency.RationalEffortLaws Z DV)
    (H : ThroughIVAgency.RationalConcernLaws Z L U)
    (S : ExpectedGratitude F A E D P R V) (J : NonObligatingAid F)
    (C : FriendlyAidJudgment F A E D P R V W M B G L U H S J)
    (h k g donorBody gift response loss good effort : F.M.Thing) (t : F.M.Time)
    (o : F.M.Operation) (motive : GiftMotive)
    (humanH : F.N.human h) (finiteH : F.M.FiniteDeterminate h)
    (humanK : F.N.human k) (finiteK : F.M.FiniteDeterminate k) (hg : F.M.God g)
    (own : F.N.directMindObject k donorBody)
    (episode : PresentImageEpisode F A k donorBody response t)
    (reason : M.reasonDirects h effort) (agree : L.agrees h k o)
    (sameEnd : H.goodIsEndOfEffort h good effort) (self : H.wantsSelf h good)
    (ignorant : J.surroundingPersonLacksUnderstanding h k)
    (benefit : S.gaveBenefit k h gift t motive) (expectation : S.expectedResponse k h gift response t)
    (judgment : S.judgedUngrateful k h gift loss t) :
    J.unsolicitedDebtWouldBind h k gift t → J.canDeclineCourteously h k gift t →
      J.tendsToDecline h k gift t := by
  have sad := F.III42 A E D P R V S k g donorBody h gift response loss t motive
    humanK finiteK hg own episode benefit expectation judgment
  have concern := (ThroughIVAgency.IV37 Z L U T DV Q H g h k good effort o hg humanH finiteH
    reason agree sameEnd self).1
  exact C.courteousRefusalPreservesIndependentConcern h k gift loss good t ignorant sad judgment concern

structure NecessaryAidLaws
    (L : EthicaPartIV.Agreement W F.conatus) (U : Understanding W F.conatus M)
    (H : ThroughIVAgency.RationalConcernLaws Z L U) (J : NonObligatingAid F) where
  necessaryAidCanBeAcceptedWithoutServility :
    ∀ h k gift good t, H.wantsOther h k good → J.necessaryHelp h k gift t →
      J.canAcceptWithoutSurrenderingJudgment h k gift t

theorem IV70s (T : (Z).asAgency.ConstitutionalContext)
    (L : EthicaPartIV.Agreement W F.conatus) (U : Understanding W F.conatus M)
    (DV : DerivationBridges F.N) (Q : ThroughIVAgency.RationalEffortLaws Z DV)
    (H : ThroughIVAgency.RationalConcernLaws Z L U) (J : NonObligatingAid F)
    (C : NecessaryAidLaws F W M B G L U H J) (h k g gift good effort : F.M.Thing)
    (t : F.M.Time) (o : F.M.Operation) (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (hg : F.M.God g) (reason : M.reasonDirects h effort) (agree : L.agrees h k o)
    (sameEnd : H.goodIsEndOfEffort h good effort) (self : H.wantsSelf h good)
    (need : J.necessaryHelp h k gift t) : J.canAcceptWithoutSurrenderingJudgment h k gift t := by
  have concern := (ThroughIVAgency.IV37 Z L U T DV Q H g h k good effort o hg human finite
    reason agree sameEnd self).1
  exact C.necessaryAidCanBeAcceptedWithoutServility h k gift good t concern need

end EthicaClosed.ThroughIIIEmbodied
