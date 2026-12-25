import Ethica.Closed.ScopedIntuitiveSeed
import Ethica.Closed.ScopedAgency

namespace EthicaClosed.ThroughVEternalKnowledge

variable (F : ThroughVEternalKnowledge)

/-- II.40's actual singleton derivation yields an adequate perceived
conclusion. If its own III.1 realization is tracked, the mental
effect, not by default its formal bearer, has the adequate cause.
No new IV/V causal-contribution rule is needed for that effect. -/
theorem adequateIntuitiveConclusionHasTracedMentalAction
    (A : ScopedAgencyLaws F.E.toThroughIVVirtue.toThroughIIIPersistence.affect)
    (h : F.M.Thing) (seed q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seen : F.N.perceivesOccurrenceIdea h seed) (adequate : F.N.AdequateIdea seed)
    (step : F.derivation.followsInMind [seed] q h) :
    F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q ∧
      (∃ e, A.causedThroughIdea h q e) ∧
      ∀ e, A.causedThroughIdea h q e → F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.Acts h e := by
  let L : ThroughIIIAgency :=
    ⟨F.E.toThroughIVVirtue.toThroughIIIPersistence,A,F.E.humanOrigin,F.E.mindOrigin,F.E.mindPart⟩
  obtain ⟨seenQ,adequateQ⟩ :=
    F.V31AdequacyFromSingletonDerivation h seed q human actual seen adequate step
  obtain ⟨existsEffect,classified⟩ := L.III01 h q human actual seenQ
  exact ⟨seenQ,adequateQ,existsEffect,fun e origin => (classified e origin).1 adequateQ⟩

/-- For the formal-mode reading, the trace must end at that very mode.
This suffices for both coordinates of the adequate-cause conclusion.
The assumption is not obtained from mere nature-following, nor does the
proof identify the eternal qualification of this explanation. -/
theorem adequateCauseOfModeWhenItIsTheTracedEffect
    (A : ScopedAgencyLaws F.E.toThroughIVVirtue.toThroughIIIPersistence.affect)
    (h : F.M.Thing) (seed q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seen : F.N.perceivesOccurrenceIdea h seed) (adequate : F.N.AdequateIdea seed)
    (step : F.derivation.followsInMind [seed] q h)
    (trace : A.causedThroughIdea h q (F.N.ideaMode q)) :
    F.N.AdequateIdea q ∧
      F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.AdequateCause h (F.N.ideaMode q) := by
  have claim := F.adequateIntuitiveConclusionHasTracedMentalAction A h seed q human actual seen adequate step
  exact ⟨claim.2.1,(claim.2.2.2 _ trace).2⟩

end EthicaClosed.ThroughVEternalKnowledge
#print axioms EthicaClosed.ThroughVEternalKnowledge.adequateIntuitiveConclusionHasTracedMentalAction
#print axioms EthicaClosed.ThroughVEternalKnowledge.adequateCauseOfModeWhenItIsTheTracedEffect
