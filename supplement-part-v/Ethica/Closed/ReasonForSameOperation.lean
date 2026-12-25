import Ethica.Closed.PraiseAndCompany
import Ethica.Closed.PracticalJudgments

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M) (G : ScopedAgencyLaws F.affect)
local notation "Z" => F.asPracticalAgency G W M B

structure OperationOpportunity where
  determinedThroughPassion : F.M.Thing → F.M.Thing → F.M.Operation → F.M.Time → Prop
  independentlyFeasible : F.M.Thing → F.M.Thing → F.M.Operation → F.M.Time → Prop
  describesSameOperation : F.M.Thing → F.M.Thing → F.M.Operation → F.M.Time → Prop
  episodeNotDependentOn : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop

structure ReasonReplacement (J : OperationOpportunity F) where
  rationalEndFits : F.M.Thing → F.M.Operation → F.M.Time → Prop
  independentIdeaOfSameOperation :
    ∀ h x o t, J.independentlyFeasible h x o t → rationalEndFits h o t →
      ∃ e i, J.describesSameOperation h e o t ∧ J.episodeNotDependentOn h e x t ∧
        F.N.perceivesOccurrenceIdea h i ∧ F.N.AdequateIdea i ∧ G.causedThroughIdea h i e

def RationallyMatchedEpisode (J : OperationOpportunity F)
    (h x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time) : Prop :=
  ∃ e, J.describesSameOperation h e o t ∧ J.episodeNotDependentOn h e x t ∧ M.reasonDirects h e

include B in
theorem retainOperationThroughAdequateIdea
    (J : OperationOpportunity F) (R : ReasonReplacement F G J)
    (h x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (available : J.independentlyFeasible h x o t) (fit : R.rationalEndFits h o t) :
    RationallyMatchedEpisode F W M J h x o t := by
  obtain ⟨e,i,ops,without,seen,adequate,source⟩ := R.independentIdeaOfSameOperation h x o t available fit
  exact ⟨e,ops,without,(((Z).IV24FromIdea h e i human finite seen source).mp adequate).1⟩

inductive AntecedentPassion | sorrow | narrowingJoy | aidingJoy | desire

structure PassionAlternatives (J : OperationOpportunity F) where
  localJoyNarrows : F.M.Thing → F.M.Thing → F.M.Time → Prop
  thisJoyAidsPower : F.M.Thing → F.M.Thing → F.M.Time → Prop
  desireBelongsToEffort : F.M.Thing → F.M.Thing → F.M.Time → Prop
  lossNeedNotBeCausalMeans :
    ∀ h x o t, F.Felt A E D h x t .sadness → J.determinedThroughPassion h x o t →
      J.independentlyFeasible h x o t
  narrowingIsDispensableInThisOperation :
    ∀ h x o t, localJoyNarrows h x t → F.Felt A E D h x t .joy →
      J.determinedThroughPassion h x o t → J.independentlyFeasible h x o t
  adequateUnderstandingRetainsUsefulOperation :
    ∀ h x o t, thisJoyAidsPower h x t → F.Felt A E D h x t .joy →
      J.determinedThroughPassion h x o t → J.independentlyFeasible h x o t
  rationalEffortCanRetainDesiredOperation :
    ∀ h x o t, F.conatus.tendsToPersist h → E.Desire h x t →
      desireBelongsToEffort h x t → J.determinedThroughPassion h x o t → J.independentlyFeasible h x o t

def PassionCase (J : OperationOpportunity F) (L : PassionAlternatives F A E D J)
    (h x : F.M.Thing) (t : F.M.Time) (k : AntecedentPassion) : Prop :=
  match k with
  | .sorrow => F.Felt A E D h x t .sadness
  | .narrowingJoy => L.localJoyNarrows h x t ∧ F.Felt A E D h x t .joy
  | .aidingJoy => L.thisJoyAidsPower h x t ∧ F.Felt A E D h x t .joy
  | .desire => E.Desire h x t ∧ L.desireBelongsToEffort h x t

include B in
theorem IV59 (J : OperationOpportunity F) (R : ReasonReplacement F G J)
    (L : PassionAlternatives F A E D J)
    (h x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (k : AntecedentPassion) (passive : F.affect.Suffers h x)
    (determined : J.determinedThroughPassion h x o t)
    (classification : PassionCase F A E D J L h x t k) (fit : R.rationalEndFits h o t) :
    F.affect.Suffers h x ∧ RationallyMatchedEpisode F W M J h x o t := by
  have available : J.independentlyFeasible h x o t := by
    cases k with
    | sorrow => exact L.lossNeedNotBeCausalMeans h x o t classification determined
    | narrowingJoy => exact L.narrowingIsDispensableInThisOperation h x o t classification.1 classification.2 determined
    | aidingJoy => exact L.adequateUnderstandingRetainsUsefulOperation h x o t classification.1 classification.2 determined
    | desire =>
      exact L.rationalEffortCanRetainDesiredOperation h x o t (F.persistence.III06 h finite)
        classification.1 classification.2 determined
  exact ⟨passive,retainOperationThroughAdequateIdea F W M B G J R h x o t human finite available fit⟩

variable (P : QualitativeParallelPower F) (I : QualitativeImageEffort F A P)
  (V : ImaginedFates F A E D P I) (Q : PracticalIntent F A P I)

structure RevaluationOfSameOperation
    (J : OperationOpportunity F) (R : ReasonReplacement F G J)
    (N : HostileAimLaws F A P I Q W) (K : JudgmentTendencyLaws F A E D P I Q) where
  outcomeUsesThisMovement : F.M.Thing → F.M.Thing → F.M.Operation → F.M.Time → Prop
  acceptableRecontextualizedEnd : F.M.Thing → F.M.Thing → F.M.Time → Prop
  goodJudgmentForAlternativeContext :
    ∀ h x z o t, ¬ N.goodInItsHostileAspect h x t → outcomeUsesThisMovement h z o t →
      acceptableRecontextualizedEnd h z t → K.judgesGood h z t
  pursuitOfThisGoodEndFitsOperation :
    ∀ h z o t, K.seeksFromNature h z t → acceptableRecontextualizedEnd h z t →
      outcomeUsesThisMovement h z o t → R.rationalEndFits h o t

include B V in
theorem IV59Aliter
    (J : OperationOpportunity F) (R : ReasonReplacement F G J)
    (N : HostileAimLaws F A P I Q W) (K : JudgmentTendencyLaws F A E D P I Q)
    (L : RevaluationOfSameOperation F A E D W G P I Q J R N K)
    (h g b k x z : F.M.Thing) (oldMovement portrayal : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (target : F.N.human k) (related : N.relatedToHatred h k x t) (remove : Q.aimsToRemove h k t)
    (available : J.independentlyFeasible h x oldMovement t)
    (sameDescription : L.outcomeUsesThisMovement h z oldMovement t)
    (endGood : L.acceptableRecontextualizedEnd h z t)
    (own : F.N.directMindObject h b) (body : F.N.Body z)
    (affects : A.imagination.affectAt b z portrayal t) (unblocked : ¬ A.imagination.blocksPresence h z t) :
    RationallyMatchedEpisode F W M J h x oldMovement t := by
  have notGood := F.IV45c1 A P I Q W N h k x t target related remove
  have judged := L.goodJudgmentForAlternativeContext h x z oldMovement t notGood sameDescription endGood
  have pursuit := F.IV19Good A E D P I V Q K h g b z portrayal t human finite hg own body affects unblocked judged
  have fit := L.pursuitOfThisGoodEndFitsOperation h z oldMovement t pursuit endGood sameDescription
  exact retainOperationThroughAdequateIdea F W M B G J R h x oldMovement t human finite available fit

end EthicaClosed.ThroughIIIEmbodied
