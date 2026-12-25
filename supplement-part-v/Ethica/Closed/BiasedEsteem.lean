import Ethica.Closed.MixedUncertainty

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency)

structure BiasedEsteemLaws where
  overesteem : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  underesteem : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  evaluates : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Idea → Prop
  wrongMeasureAgainstSameObject :
    ∀ h k e i, (overesteem h k e ∨ underesteem h k e) →
      evaluates h k e i → ¬ F.M.agreesWith i (F.M.ideatum i)
  excessOrDefectBlocksKnownBenefit :
    ∀ h k e i, (overesteem h k e ∨ underesteem h k e) →
      evaluates h k e i → ¬ F.M.isTrueIdea i → F.V.evaluation.Bad h e

/-- Only the same idea's disagreement with its own object enters
A6 and II.41. No practical obstruction follows from this lemma. -/
theorem IV48NotReasonAtSameObjectMismatch (S : F.asAgency.ConstitutionalContext)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (K : KnowledgeRoutes F.N) (B : KnowledgeKindBridges F.N K R E)
    (h : F.M.Thing) (i : F.M.Idea) (human : F.N.human h) (existsH : F.M.Exists h)
    (notMatch : ¬ F.M.agreesWith i (F.M.ideatum i)) :
    ¬ F.M.isTrueIdea i ∧ ¬ IsKind F.N K h i .second := by
  have notTrue : ¬ F.M.isTrueIdea i := fun truth =>
    notMatch (EthicaPartI.Core.A6 F.V.core.toThroughII.I.val i truth)
  exact ⟨notTrue,fun reason =>
    notTrue (((F.asAgency.atConstitution S).II41 R E X K B h human existsH i).2 (.inl reason))⟩

theorem IV48 (S : F.asAgency.ConstitutionalContext)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (K : KnowledgeRoutes F.N) (B : KnowledgeKindBridges F.N K R E)
    (C : ThroughIIConstitution.ReflectedCertaintyLaws (F.asAgency.atConstitution S) R)
    (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
    (V : CertainUtilityLaws F S R K C U) (J : BiasedEsteemLaws F)
    (h k g e : F.M.Thing) (i : F.M.Idea)
    (hh : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (biased : J.overesteem h k e ∨ J.underesteem h k e) (scope : J.evaluates h k e i) :
    ¬ IsKind F.N K h i .second ∧ F.V.evaluation.Bad h e ∧ U.impedesUnderstanding h e := by
  obtain ⟨notTrue,notReason⟩ := F.IV48NotReasonAtSameObjectMismatch S R E X K B h i hh finite.1
    (J.wrongMeasureAgainstSameObject h k e i biased scope)
  have bad := J.excessOrDefectBlocksKnownBenefit h k e i biased scope notTrue
  exact ⟨notReason,bad,(F.IV27 S R E X K B C U V h g e hh finite hg).2 bad⟩

end EthicaClosed.ThroughIVAgency

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
  (V : ImaginedFates F A E D P R) (U : SocialImageTransfer F A E D P R V)
  (C : AssertiveImageEffort F A E D P R)

structure InwardPraiseLaws where
  seesOverpraiseFrom : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  acceptsInOwnName : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  esteemOfSelfBeyondMeasure : F.M.Thing → F.M.Thing → F.M.Time → Prop
  selfLove : F.M.Thing → F.M.Time → Prop
  takesSamePraiseAsCauseOfJoy :
    ∀ h k x t, seesOverpraiseFrom h k x t →
      U.depictsJoy .protect h h x t ∧ (U.depictsJoy .protect h h x t → F.Felt A E D h x t .joy)
  affirmationOfSamePraiseMakesItReadilyAccepted :
    ∀ h k x t, seesOverpraiseFrom h k x t →
      C.affirmsOf h h x t → acceptsInOwnName h k x t
  acceptanceUnderSelfLoveInflatesThisAssessment :
    ∀ h k x t, seesOverpraiseFrom h k x t → acceptsInOwnName h k x t →
      selfLove h t → esteemOfSelfBeyondMeasure h x t

theorem IV49 (J : InwardPraiseLaws F A E D P R V U C)
    (h g b k x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b x t)
    (predicated : C.predicatedOf h h x t)
    (negScope : U.depictsSadness .protect h h x t → F.Felt A E D h x t .sadness)
    (praiseSeen : J.seesOverpraiseFrom h k x t) (selfLove : J.selfLove h t) :
    F.Felt A E D h x t .joy ∧ J.acceptsInOwnName h k x t ∧ J.esteemOfSelfBeyondMeasure h x t := by
  obtain ⟨depicts,feels⟩ := J.takesSamePraiseAsCauseOfJoy h k x t praiseSeen
  have affirms := (F.III25 A E D P R V U C h g b h x o t human finite hg own episode predicated
    (.inl ⟨rfl,feels,negScope⟩)).1 depicts
  have accepts := J.affirmationOfSamePraiseMakesItReadilyAccepted h k x t praiseSeen affirms
  exact ⟨feels depicts,accepts,J.acceptanceUnderSelfLoveInflatesThisAssessment h k x t praiseSeen accepts selfLove⟩


section PresentedPraise

variable (Q : QualitativeParallelPower F) (T : PresentedImageEffort F A Q)
  (K : PredicatedPresentationEffort F A E D Q T)

/-- Three distinct steps: experiencing joy on this praise, taking its
same content as one's own, and applying it beyond measure. The last
step does not follow just from experiencing joy. -/
structure PresentedInwardPraise where
  seesOverpraiseFrom : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  acceptsInOwnName : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  esteemOfSelfBeyondMeasure : F.M.Thing → F.M.Thing → F.M.Time → Prop
  selfLove : F.M.Thing → F.M.Time → Prop
  samePraiseBringsJoy : ∀ h k u x t, seesOverpraiseFrom h k u x t → F.Felt A E D h x t .joy
  affirmativeEffortAdmitsSamePraise : ∀ h k u x t, seesOverpraiseFrom h k u x t →
    K.affirmsOf h h u t → acceptsInOwnName h k u t
  acceptedOverpraiseUnderSelfLoveInflatesEstimate : ∀ h k u x t, seesOverpraiseFrom h k u x t →
    acceptsInOwnName h k u t → selfLove h t → esteemOfSelfBeyondMeasure h u t

/-- Fix the praise's speaker, content and the distinct resulting
joy. Accepting the content does not itself assert overestimation. -/
theorem IV49AcceptsExactPresentedPraise
    (J : PresentedInwardPraise F A E D Q T K)
    (h g b k u x : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b u t)
    (paired : K.pairedPresentation h h u x episode.operation t)
    (praiseSeen : J.seesOverpraiseFrom h k u x t) :
    F.Felt A E D h x t .joy ∧ J.acceptsInOwnName h k u t := by
  have felt := J.samePraiseBringsJoy h k u x t praiseSeen
  have affirms := F.affirmsFromPresentedJoy A E D Q T K h g b h u x t human finite hg own episode paired felt
  exact ⟨felt,J.affirmativeEffortAdmitsSamePraise h k u x t praiseSeen affirms⟩

theorem IV49Presented (J : PresentedInwardPraise F A E D Q T K)
    (h g b k u x : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b u t)
    (paired : K.pairedPresentation h h u x episode.operation t)
    (praiseSeen : J.seesOverpraiseFrom h k u x t) (selfLove : J.selfLove h t) :
    F.Felt A E D h x t .joy ∧ J.acceptsInOwnName h k u t ∧ J.esteemOfSelfBeyondMeasure h u t := by
  obtain ⟨felt,accepts⟩ := F.IV49AcceptsExactPresentedPraise A E D Q T K J h g b k u x t
    human finite hg own episode paired praiseSeen
  exact ⟨felt,accepts,J.acceptedOverpraiseUnderSelfLoveInflatesEstimate h k u x t praiseSeen accepts selfLove⟩

end PresentedPraise

end EthicaClosed.ThroughIIIEmbodied
