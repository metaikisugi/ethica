import Ethica.Closed.ScopedCommonGood
import Ethica.Closed.ReasonedEnds

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII

variable (F : ThroughIVAgency)

/-- The actual origin of this effect is registered in a perceived
idea. Neither adequate content alone nor general human agency
supplies this origin. -/
def RationalOriginFor (h e : F.M.Thing) : Prop :=
  ∃ i, F.N.perceivesOccurrenceIdea h i ∧ F.agency.causedThroughIdea h i e ∧
    F.N.AdequateIdea i

theorem IV24OriginSplit (h e : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) :
    F.RationalOriginFor h e ↔ F.V.evaluation.VirtuousPower h e ∧
      ∃ i, F.N.perceivesOccurrenceIdea h i ∧ F.agency.causedThroughIdea h i e := by
  constructor
  · rintro ⟨i,seen,source,adequate⟩
    exact ⟨(F.IV23 h e i human actual seen source).2 adequate,i,seen,source⟩
  · rintro ⟨virtue,i,seen,source⟩
    exact ⟨i,seen,source,Classical.byContradiction
      (fun notAdequate => (F.IV23 h e i human actual seen source).1 notAdequate virtue)⟩

/-- One shared adequate premise links the registered action to a
specific derivation. Membership does not make pursuing the
conclusion the end of that action. No general effort-to-derivation
bridge is used. -/
theorem IV26FromRegisteredPremises (K : F.asAgency.ConstitutionalContext) (D : DerivationBridges F.N)
    (h e : F.M.Thing) (ps : List F.M.Idea) (i q : F.M.Idea)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (used : i ∈ ps) (source : F.agency.causedThroughIdea h i e)
    (derives : D.followsInMind ps q h)
    (premises : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p) :
    F.V.effort.effectOfPersistence h e ∧
      F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q := by
  obtain ⟨seen,adequate⟩ := premises i used
  have virtue := (F.IV23 h e i human finite.1 seen source).2 adequate
  exact ⟨(F.V.IV22cForVirtue h e finite virtue).2.1,
    (F.asAgency.atConstitution K).II40 D h ps q human finite.1 derives premises⟩


/-- The derived idea must evaluate the very benefit being claimed.
An obstruction only transfers from that established benefit when
the same directed obstruction is certified. -/
theorem IV27AtDerivedTarget (K : F.asAgency.ConstitutionalContext) (D : DerivationBridges F.N)
    (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
    (h e y : F.M.Thing) (ps : List F.M.Idea) (i q : F.M.Idea)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (used : i ∈ ps) (source : F.agency.causedThroughIdea h i e)
    (derives : D.followsInMind ps q h)
    (premises : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p)
    (good : F.V.evaluation.Good h y) (target : U.evaluatesTarget h q y) :
    F.V.effort.effectOfPersistence h e ∧ U.understandsIn h q ∧
      U.contributesToUnderstanding h y ∧
      ∀ x, F.V.evaluation.blocksHaving h x y →
        F.V.evaluation.certainlyKnowsObstruction h x y → U.impedesUnderstanding h x := by
  obtain ⟨persists,seen,adequate⟩ :=
    F.IV26FromRegisteredPremises K D h e ps i q human finite used source derives premises
  have understood := U.b26AdequateDerivationIsUnderstanding h q seen adequate
  have considered := U.b27GoodEvaluationPreservesSameTarget h y q good understood target
  have contributes := F.V.IV26 U h y finite considered
  exact ⟨persists,understood,contributes,fun x blocks warranted =>
    U.b27ObstructionInheritedOnlyForSpecifiedBenefit h x y blocks warranted contributes⟩


/-- A constructive IV.28 reading on adequate cognitive candidates,
not a ranking of the existing practical predicate Good and not a
ranking of every action. The same candidate can cause distinct
virtuous effects in different people. -/
theorem IV28ScopedCognitiveAndAct (K : F.asAgency.ConstitutionalContext)
    (Q : EssenceInvolvementBridges F.N)
    (C : (F.asAgency.atConstitution K).ScopedEncounterContent)
    (D : (F.asAgency.atConstitution K).ScopedDivineFeatureLaws Q C)
    (R : (F.asAgency.atConstitution K).ScopedCommonGoodLaws D.toScopedFeatureProjection)
    (g : F.M.Thing) (god : F.M.God g) :
    let S := F.asAgency.atConstitution K
    ∃ i, F.M.ideatum i = .existence g ∧
      ∀ h, F.N.human h → F.M.FiniteDeterminate h →
        S.cognitiveCandidate h i ∧
        (∀ q, S.cognitiveCandidate h q → S.cognitiveAtMost q i) ∧
        ∃ e, F.agency.causedThroughIdea h i e ∧ F.V.evaluation.VirtuousPower h e := by
  let S := F.asAgency.atConstitution K
  obtain ⟨i,tag,shared⟩ := S.IV36FromScopedCommonFeature Q C D R g god
  refine ⟨i,tag,fun h human actual => ?_⟩
  obtain ⟨admitted,greatest⟩ := shared h human actual.1
  obtain ⟨e,source⟩ := (F.asAgency.III01 h i human actual.1 admitted.1).1
  have virt := (F.IV23 h e i human actual.1 admitted.1 source).2 admitted.2.2
  exact ⟨admitted,greatest,e,source,virt⟩

/-- A partial reconstruction useful downstream of IV.28: the
    cognitive candidate is maximal in the explicit cognitive order,
    and its actual virtuous effect is an expression of the same
    person's effort. Neither practical goodness of the candidate nor
    maximality over practical efforts is used or asserted. -/
theorem IV28ScopedCognitiveActAndIntrinsicEffort (K : F.asAgency.ConstitutionalContext)
    (Q : EssenceInvolvementBridges F.N)
    (C : (F.asAgency.atConstitution K).ScopedEncounterContent)
    (D : (F.asAgency.atConstitution K).ScopedDivineFeatureLaws Q C)
    (R : (F.asAgency.atConstitution K).ScopedCommonGoodLaws D.toScopedFeatureProjection)
    (g : F.M.Thing) (god : F.M.God g) :
    let S := F.asAgency.atConstitution K
    ∃ i, F.M.ideatum i = .existence g ∧
      ∀ h, F.N.human h → F.M.FiniteDeterminate h →
        S.cognitiveCandidate h i ∧
        (∀ q, S.cognitiveCandidate h q → S.cognitiveAtMost q i) ∧
        ∃ e, F.agency.causedThroughIdea h i e ∧ F.V.evaluation.VirtuousPower h e ∧
          F.V.effort.effectOfPersistence h e := by
  obtain ⟨i,tag,scope⟩ := F.IV28ScopedCognitiveAndAct K Q C D R g god
  refine ⟨i,tag,?_⟩
  intro h human finite
  obtain ⟨candidate,top,e,source,virtue⟩ := scope h human finite
  exact ⟨candidate,top,e,source,virtue,(F.V.IV22cForVirtue h e finite virtue).2.1⟩


end EthicaClosed.ThroughIVAgency

#print axioms EthicaClosed.ThroughIVAgency.IV24OriginSplit
#print axioms EthicaClosed.ThroughIVAgency.IV26FromRegisteredPremises
#print axioms EthicaClosed.ThroughIVAgency.IV27AtDerivedTarget
#print axioms EthicaClosed.ThroughIVAgency.IV28ScopedCognitiveAndAct
