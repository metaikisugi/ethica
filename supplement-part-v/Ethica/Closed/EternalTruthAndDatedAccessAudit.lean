import Ethica.Closed.DirectedIntellectualLoveAudit

namespace EthicaClosed.ThroughVEternalKnowledge
open EthicaPartV
variable (F : ThroughVEternalKnowledge)

/-- An explicit time-indexed presentation condition, not the
definition of either atemporal truth or the mind's existence. -/
def DatedIdeaAvailability (h : F.M.Thing) (i : F.M.Idea) (t : F.M.Time) : Prop :=
  F.N.perceivesOccurrenceIdea h i ∧ F.M.existsAtTime F.M.actualCase t (F.N.ideaMode i)

theorem V37PreservesTrueAspectWithoutDatedAvailability
    {J : F.DivineFeatureContext} {R : F.IntuitiveCausalLaws J}
    {L : F.IntuitiveJoyLaws J R} (O : F.IrremovabilityReading L)
    (h g : F.M.Thing) (q : F.M.Idea) (t : F.M.Time)
    (loves : IntellectuallyLoves L.love h g q) (eternal : L.love.eternalLoveAspect q)
    (unavailable : ¬ F.DatedIdeaAvailability h q t) :
    (¬ F.DatedIdeaAvailability h q t) ∧
      ∀ y, ¬ O.contrary y q ∧ ¬ O.removes y q :=
  ⟨unavailable,F.V37NoRemovalOfTrueAspect O q (O.eternalExpressionIsTrue h g q loves eternal)⟩
end EthicaClosed.ThroughVEternalKnowledge

#print axioms EthicaClosed.ThroughVEternalKnowledge.V37PreservesTrueAspectWithoutDatedAvailability
