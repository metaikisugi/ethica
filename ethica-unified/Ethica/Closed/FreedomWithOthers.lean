import Ethica.Closed.FriendshipAndFidelity

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M) (G : ScopedAgencyLaws F.affect)
local notation "Z" => F.asPracticalAgency G W M B

structure CivicOpportunity where
  followsCommonDecisionByReason : F.M.Case → F.M.Thing → F.M.Thing → Prop
  rationalOption : F.M.Case → F.M.Thing → F.M.Operation → Prop
  commonDecisionApplies : F.M.Case → F.M.Thing → F.M.Thing → F.M.Operation → Prop
  sameSubjectComparison : F.M.Case → F.M.Case → F.M.Thing → Prop

def WiderPracticalFreedom (C : CivicOpportunity F) (civil alone : F.M.Case) (h : F.M.Thing) : Prop :=
  (∀ o, C.rationalOption alone h o → C.rationalOption civil h o) ∧
    ∃ o, C.rationalOption civil h o ∧ ¬ C.rationalOption alone h o

structure CivilReasonLaws
    (L : EthicaPartIV.Agreement W F.conatus) (U : Understanding W F.conatus M)
    (H : ThroughIVAgency.RationalConcernLaws Z L U) (J : FearGuidance F)
    (S : ThroughIVAgency.FidelityScope Z L) (C : CivicOpportunity F) where
  rationalObedienceWouldNotBeFoundedInFear :
    ∀ v h e f x t, C.followsCommonDecisionByReason v h e →
      J.movedToThisGoodBy h f x t → M.reasonDirects h f
  commonConcernAndGenuineCompactYieldRationalParticipation :
    ∀ v h k e x o, C.commonDecisionApplies v h k o → S.genuineCompact h k o →
      H.wantsOther h k x → M.reasonDirects h e → C.followsCommonDecisionByReason v h e
  cooperativeOrderPreservesExistingRationalOptions :
    ∀ v w h e, C.sameSubjectComparison v w h → C.followsCommonDecisionByReason v h e →
      ∀ o, C.rationalOption w h o → C.rationalOption v h o
  cooperativeOrderProvidesAnAdditionalRationalOption :
    ∀ v w h e, C.sameSubjectComparison v w h → C.followsCommonDecisionByReason v h e →
      ∃ o, C.rationalOption v h o ∧ ¬ C.rationalOption w h o

theorem IV73RationalParticipationWithoutFear (T : (Z).asAgency.ConstitutionalContext)
    (L : EthicaPartIV.Agreement W F.conatus) (U : Understanding W F.conatus M)
    (DV : DerivationBridges F.N) (Q : ThroughIVAgency.RationalEffortLaws Z DV)
    (H : ThroughIVAgency.RationalConcernLaws Z L U) (J : FearGuidance F)
    (S : ThroughIVAgency.FidelityScope Z L) (C : CivicOpportunity F)
    (K : CivilReasonLaws F W M B G L U H J S C)
    (SD : SadnessInScope F A E D)
    (I : TemporalImageCore F A) (DF : DatedDoubt F A I)
    (civic : F.M.Case) (g h k good e fear obedience loss : F.M.Thing)
    (o : F.M.Operation) (i : F.M.Idea) (t : F.M.Time) (r : TimeReference)
    (hg : F.M.God g) (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (reason : M.reasonDirects h e) (accord : L.agrees h k o)
    (purpose : H.goodIsEndOfEffort h good e) (self : H.wantsSelf h good)
    (actualCompact : S.genuineCompact h k o) (applies : C.commonDecisionApplies civic h k o)
    (fearEpisode : F.IsHopeOrFear A E D I DF h fear i t r .sadness)
    (asAvoidance : J.doesThisGoodToAvoid h obedience loss t) :
    C.followsCommonDecisionByReason civic h e ∧ ¬ J.movedToThisGoodBy h fear obedience t := by
  have concern := (ThroughIVAgency.IV37 Z L U T DV Q H g h k good e o hg human finite reason accord purpose self).1
  have participates := K.commonConcernAndGenuineCompactYieldRationalParticipation civic h k e good o
    applies actualCompact concern reason
  have noFear : ¬ J.movedToThisGoodBy h fear obedience t := by
    intro guides
    have irrational := (F.IV63 A E D W M B SD J I DF h fear obedience loss i t r fearEpisode guides asAvoidance).2.2
    exact irrational (K.rationalObedienceWouldNotBeFoundedInFear civic h e fear obedience t participates guides)
  exact ⟨participates,noFear⟩

theorem IV73 (T : (Z).asAgency.ConstitutionalContext)
    (L : EthicaPartIV.Agreement W F.conatus) (U : Understanding W F.conatus M)
    (DV : DerivationBridges F.N) (Q : ThroughIVAgency.RationalEffortLaws Z DV)
    (H : ThroughIVAgency.RationalConcernLaws Z L U) (J : FearGuidance F)
    (S : ThroughIVAgency.FidelityScope Z L) (C : CivicOpportunity F)
    (K : CivilReasonLaws F W M B G L U H J S C)
    (SD : SadnessInScope F A E D)
    (I : TemporalImageCore F A) (DF : DatedDoubt F A I)
    (civic alone : F.M.Case) (g h k good e fear obedience loss : F.M.Thing)
    (o : F.M.Operation) (i : F.M.Idea) (t : F.M.Time) (r : TimeReference)
    (hg : F.M.God g) (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (reason : M.reasonDirects h e) (accord : L.agrees h k o)
    (purpose : H.goodIsEndOfEffort h good e) (self : H.wantsSelf h good)
    (actualCompact : S.genuineCompact h k o) (applies : C.commonDecisionApplies civic h k o)
    (compare : C.sameSubjectComparison civic alone h)
    (fearEpisode : F.IsHopeOrFear A E D I DF h fear i t r .sadness)
    (asAvoidance : J.doesThisGoodToAvoid h obedience loss t) :
    C.followsCommonDecisionByReason civic h e ∧ ¬ J.movedToThisGoodBy h fear obedience t ∧
      WiderPracticalFreedom F C civic alone h := by
  obtain ⟨participates,noFear⟩ :=
    F.IV73RationalParticipationWithoutFear A E D W M B G T L U DV Q H J S C K SD I DF
      civic g h k good e fear obedience loss o i t r hg human finite reason accord purpose self
      actualCompact applies fearEpisode asAvoidance
  exact ⟨participates,noFear,K.cooperativeOrderPreservesExistingRationalOptions civic alone h e compare participates,
    K.cooperativeOrderProvidesAnAdditionalRationalOption civic alone h e compare participates⟩

variable (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P) (I : PracticalIntent F A P R)

theorem IV73s (T : (Z).asAgency.ConstitutionalContext)
    (L : EthicaPartIV.Agreement W F.conatus) (U : Understanding W F.conatus M)
    (DV : DerivationBridges F.N) (Q : ThroughIVAgency.RationalEffortLaws Z DV)
    (J : ThroughIVAgency.RationalConcernLaws Z L U)
    (H : HostileAimLaws F A P R I W) (C : GenerousReplyLaws F A P R I W H)
    (g h k good e hostility : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (hg : F.M.God g) (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (reason : M.reasonDirects h e) (accord : L.agrees h k o)
    (purpose : J.goodIsEndOfEffort h good e) (self : J.wantsSelf h good)
    (linked : H.relatedToHatred k h hostility t) (toward : I.aimsToRemove k h t)
    (guides : C.guidedInThisReply h k t) (sees : C.recognizesHostileAspect h k hostility t)
    (available : C.generousAlternativeAvailable h k t) :
    J.wantsOther h k good ∧ C.aimsToAvoidReciprocalHatred h k t ∧ C.strivesForGenerosity h k t :=
  ⟨(ThroughIVAgency.IV37 Z L U T DV Q J g h k good e o hg human finite reason accord purpose self).1,
    F.IV46 A P R I W H C h k hostility t human linked toward guides sees available⟩

end EthicaClosed.ThroughIIIEmbodied
