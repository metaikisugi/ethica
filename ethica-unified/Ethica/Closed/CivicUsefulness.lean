import Ethica.Closed.ScopedRationalEffort
import Ethica.Closed.OrganizationalContinuity

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency)
  (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)

structure CivicUsefulnessLaws where
  memberOf : F.M.Thing → F.M.Thing → Prop
  bringsConcord : F.M.Thing → F.M.Thing → Prop
  causesDiscord : F.M.Thing → F.M.Thing → Prop
  enablesEffort : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  memberConcordEnablesAReasonedEffort :
    ∀ c h x, memberOf h c → bringsConcord c x →
      ∃ e, enablesEffort c h x e ∧ F.V.practical.reasonDirects h e
  realizedContributionCompletesGoodJudgment :
    ∀ (D : DerivationBridges F.N) (P : RationalEffortLaws F D) c h x e i,
      enablesEffort c h x e → P.asAnEffortOfUnderstanding h e i →
      U.understandsIn h i → F.V.evaluation.Good h x
  discordObstructsAParticularKnownGood :
    ∀ c h x, memberOf h c → causesDiscord c x →
      ∃ y, F.V.evaluation.Good h y ∧ F.V.evaluation.blocksHaving h x y ∧
        F.V.evaluation.certainlyKnowsObstruction h x y

/-- The collective relation does not supply a new evaluation. Use
an actual derivation for the specified member and an independently
certified good; any impediment must be certified against that good. -/
theorem IV40AtMembersDerivedTarget
    (memberOf : F.M.Thing → F.M.Thing → Prop)
    (A : F.asAgency.ConstitutionalContext) (D : DerivationBridges F.N)
    (c h e y : F.M.Thing) (ps : List F.M.Idea) (i q : F.M.Idea)
    (member : memberOf h c) (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (used : i ∈ ps) (source : F.agency.causedThroughIdea h i e)
    (derives : D.followsInMind ps q h)
    (premises : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p)
    (good : F.V.evaluation.Good h y) (target : U.evaluatesTarget h q y) :
    memberOf h c ∧ U.understandsIn h q ∧ U.contributesToUnderstanding h y ∧
    (∀ x, F.V.evaluation.blocksHaving h x y →
      F.V.evaluation.certainlyKnowsObstruction h x y → U.impedesUnderstanding h x) := by
  obtain ⟨_,understood,contributes,impedes⟩ :=
    F.IV27AtDerivedTarget A D U h e y ps i q human finite used source derives premises good target
  exact ⟨member,understood,contributes,impedes⟩

theorem IV40 (A : F.asAgency.ConstitutionalContext)
    (D : DerivationBridges F.N) (P : RationalEffortLaws F D)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (K : KnowledgeRoutes F.N) (B : KnowledgeKindBridges F.N K R E)
    (C : ThroughIIConstitution.ReflectedCertaintyLaws (F.asAgency.atConstitution A) R)
    (L : CertainUtilityLaws F A R K C U) (J : CivicUsefulnessLaws F U)
    (c h g x : F.M.Thing) (member : J.memberOf h c)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g) :
    (J.bringsConcord c x → F.V.evaluation.Good h x ∧ U.contributesToUnderstanding h x) ∧
    (J.causesDiscord c x → F.V.evaluation.Bad h x ∧ U.impedesUnderstanding h x) := by
  have concerns := F.IV27 A R E X K B C U L h g x hh fh hg
  constructor
  · intro concord
    obtain ⟨e,enabled,reasoned⟩ := J.memberConcordEnablesAReasonedEffort c h x member concord
    obtain ⟨_,i,effort,understanding⟩ := F.IV26RationalEffort A D P U h e hh fh reasoned
    have good := J.realizedContributionCompletesGoodJudgment D P c h x e i enabled effort understanding
    exact ⟨good,concerns.1 good⟩
  · intro discord
    have bad : F.V.evaluation.Bad h x := J.discordObstructsAParticularKnownGood c h x member discord
    exact ⟨bad,concerns.2 bad⟩

end EthicaClosed.ThroughIVAgency
