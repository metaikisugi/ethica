import Ethica.Closed.OperativeCommonAttribute

namespace EthicaClosed.ThroughIVAgency

variable (F : ThroughIVAgency)

/-- This is a comparison between two epistemic profiles on the
same carrier. It need not describe a transition in physical time. -/
def NewAdequateAccess (prior : EthicaPartII.Vocabulary F.M)
    (h : F.M.Thing) (i : F.M.Idea) : Prop :=
  ¬ prior.perceivesOccurrenceIdea h i ∧ F.N.perceivesOccurrenceIdea h i ∧ F.N.AdequateIdea i

/-- When a reason-guided plan has a named beneficiary and good,
whether it realizes a gain is an independent explanatory bridge. -/
structure CognitiveBenefitLaws (prior : EthicaPartII.Vocabulary F.M) where
  directsTo : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Thing → Prop
  intellectualContribution : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Thing → Prop

/-- Bodily and cognitive benefits use different witnesses. A
successful cognitive aid does not require an efficient cause of
the recipient's body, and the bodily branch does not claim an
increase in understanding. -/
inductive ScopedBenefit (prior : EthicaPartII.Vocabulary F.M)
    (C : F.CognitiveBenefitLaws prior) (actor recipient deed : F.M.Thing) : Prop
  | bodily {b : F.M.Thing} {o : F.M.Operation} :
      F.V.practical.reasonDirects actor deed → F.V.evaluation.Good recipient deed →
      F.BodilyEffectWitness recipient b deed o → ScopedBenefit prior C actor recipient deed
  | cognitive {i : F.M.Idea} :
      F.V.practical.reasonDirects actor deed → C.directsTo actor recipient i deed →
      C.intellectualContribution actor recipient i deed → F.NewAdequateAccess prior recipient i →
      ScopedBenefit prior C actor recipient deed

theorem noNewAdequateAccessIfAlreadyPerceived (prior : EthicaPartII.Vocabulary F.M)
    (h : F.M.Thing) (i : F.M.Idea) (seen : prior.perceivesOccurrenceIdea h i) :
    ¬ F.NewAdequateAccess prior h i :=
  fun gain => gain.1 seen

end EthicaClosed.ThroughIVAgency

#print axioms EthicaClosed.ThroughIVAgency.noNewAdequateAccessIfAlreadyPerceived
