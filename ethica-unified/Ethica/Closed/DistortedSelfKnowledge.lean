import Ethica.Closed.SelfLimitationAffects

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV ThroughIIConstitution
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)

inductive SelfEstimateSide | above | below

structure SelfEstimateOrder where
  eligible : F.M.Thing → Prop
  valuesSelfExcessively : F.M.Thing → Prop
  valuesSelfTooLittle : F.M.Thing → Prop
  excessDueToSelfLove : F.M.Thing → F.M.Thing → F.M.Time → Prop
  sadnessUnderstatesSelf : F.M.Thing → F.M.Thing → F.M.Time → Prop
  noMoreDistorted : SelfEstimateSide → F.M.Thing → SelfEstimateSide → F.M.Thing → Prop
  noMoreIgnorant : F.M.Thing → F.M.Thing → Prop

def DistortedEstimate (J : SelfEstimateOrder F) (h : F.M.Thing) (s : SelfEstimateSide) : Prop :=
  match s with
  | .above => J.valuesSelfExcessively h ∧ ∃ x t, J.excessDueToSelfLove h x t ∧ F.Felt A E D h x t .joy
  | .below => J.valuesSelfTooLittle h ∧ ∃ x t, J.sadnessUnderstatesSelf h x t ∧ F.Felt A E D h x t .sadness

structure EstimateIgnoranceTransfer (J : SelfEstimateOrder F) where
  distortionOrderToIgnorance :
    ∀ h k s r, DistortedEstimate F A E D J h s → DistortedEstimate F A E D J k r →
      J.noMoreDistorted r k s h → J.noMoreIgnorant k h
  otherCandidatesDoNotExceed :
    ∀ h k s, DistortedEstimate F A E D J h s → J.eligible k →
      (∀ r, ¬ DistortedEstimate F A E D J k r) → J.noMoreIgnorant k h

theorem IV55 (J : SelfEstimateOrder F) (L : EstimateIgnoranceTransfer F A E D J)
    (h : F.M.Thing) (s : SelfEstimateSide)
    (self : DistortedEstimate F A E D J h s)
    (maximal : ∀ k r, J.eligible k → DistortedEstimate F A E D J k r → J.noMoreDistorted r k s h) :
    ∀ k, J.eligible k → J.noMoreIgnorant k h := by
  intro k eligible
  by_cases any : ∃ r, DistortedEstimate F A E D J k r
  · obtain ⟨r,dr⟩ := any
    exact L.distortionOrderToIgnorance h k s r self dr (maximal k r eligible dr)
  · exact L.otherCandidatesDoNotExceed h k s self eligible (fun r hr => any ⟨r,hr⟩)

variable (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M) (G : ScopedAgencyLaws F.affect)
local notation "Z" => F.asPracticalAgency G W M B

structure ReflectivePracticalLimits (J : SelfEstimateOrder F)
    (R : TruthBridges F.N) (C : ReflectedCertaintyLaws F.C R) where
  knowsBasisInThisAct : F.M.Thing → F.M.Thing → Prop
  noMoreIncapable : F.M.Thing → F.M.Thing → Prop
  greatestIgnoranceExcludesKnowledgeOfBasis :
    ∀ h, (∀ k, J.eligible k → J.noMoreIgnorant k h) → ∀ e, ¬ knowsBasisInThisAct h e
  rationalActHasTrueSelfRepresentation :
    ∀ h e, M.reasonDirects h e →
      ∃ i, F.M.FiniteDeterminate (F.N.ideaMode i) ∧ F.N.perceivesOccurrenceIdea h i ∧
        F.M.isTrueIdea i ∧ C.hasTruthInThisPerspective h i ∧ G.causedThroughIdea h i e
  reflectionKnowsBasisOfSameAct :
    ∀ h e i, F.conatus.effectOfPersistence h e → M.reasonDirects h e →
      G.causedThroughIdea h i e → C.certainOf h i → knowsBasisInThisAct h e
  absenceOfVirtuousActsBoundsIncapacity :
    ∀ h, (∀ e, ¬ W.VirtuousPower h e) → ∀ k, J.eligible k → noMoreIncapable k h

include B in
/-- Reflection must track the same actual virtuous effect.
No premise about a ranking of self-evaluations is used here. -/
theorem IV56ReflectsBasisOfVirtuousEffect (J : SelfEstimateOrder F)
    (R : TruthBridges F.N) (C : ReflectedCertaintyLaws F.C R)
    (P : ReflectivePracticalLimits F W M G J R C)
    (h g e : F.M.Thing) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (virtue : W.VirtuousPower h e) :
    P.knowsBasisInThisAct h e := by
  have reason := (((Z).V.IV24 h e finite human).mp virtue).1
  have sameEffort := ((Z).V.IV22cForVirtue h e finite virtue).2.1
  obtain ⟨i,fi,seen,truth,here,same⟩ := P.rationalActHasTrueSelfRepresentation h e reason
  have certainty := (F.C.II43 R C h g i human finite.1 hg fi seen truth here).1
  exact P.reflectionKnowsBasisOfSameAct h e i sameEffort reason same certainty

include B in
theorem IV56 (J : SelfEstimateOrder F) (L : EstimateIgnoranceTransfer F A E D J)
    (R : TruthBridges F.N) (C : ReflectedCertaintyLaws F.C R)
    (P : ReflectivePracticalLimits F W M G J R C)
    (h g : F.M.Thing) (s : SelfEstimateSide) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (self : DistortedEstimate F A E D J h s)
    (maximal : ∀ k r, J.eligible k → DistortedEstimate F A E D J k r → J.noMoreDistorted r k s h) :
    (∀ e, ¬ W.VirtuousPower h e) ∧ ∀ k, J.eligible k → P.noMoreIncapable k h := by
  have ignorance := F.IV55 A E D J L h s self maximal
  have noVirtue (e : F.M.Thing) (virtue : W.VirtuousPower h e) : False := by
    exact P.greatestIgnoranceExcludesKnowledgeOfBasis h ignorance e
      (F.IV56ReflectsBasisOfVirtuousEffect W M B G J R C P h g e human finite hg virtue)
  exact ⟨noVirtue,P.absenceOfVirtuousActsBoundsIncapacity h noVirtue⟩

structure AffectExposure (J : SelfEstimateOrder F)
    (R : TruthBridges F.N) (C : ReflectedCertaintyLaws F.C R)
    (P : ReflectivePracticalLimits F W M G J R C) where
  noMoreLiable : F.M.Thing → F.M.Thing → Prop
  liabilityFollowsSameIncapacityOrder :
    ∀ k h, J.eligible k → P.noMoreIncapable k h → noMoreLiable k h

include B in
theorem IV56c (J : SelfEstimateOrder F) (L : EstimateIgnoranceTransfer F A E D J)
    (R : TruthBridges F.N) (C : ReflectedCertaintyLaws F.C R)
    (P : ReflectivePracticalLimits F W M G J R C) (X : AffectExposure F W M G J R C P)
    (h g : F.M.Thing) (s : SelfEstimateSide) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (self : DistortedEstimate F A E D J h s)
    (maximal : ∀ k r, J.eligible k → DistortedEstimate F A E D J k r → J.noMoreDistorted r k s h) :
    ∀ k, J.eligible k → X.noMoreLiable k h := by
  have bound := (F.IV56 A E D W M B G J L R C P h g s human finite hg self maximal).2
  exact fun k ck => X.liabilityFollowsSameIncapacityOrder k h ck (bound k ck)

end EthicaClosed.ThroughIIIEmbodied
