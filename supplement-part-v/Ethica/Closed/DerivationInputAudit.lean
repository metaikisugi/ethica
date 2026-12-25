import Ethica.Closed.V31OccurrenceControl
import Ethica.Closed.DivineFeatureRepresentationAudit

namespace EthicaPartII.DerivationBridges
variable {M : EthicaPartI} {N : Vocabulary M}

/-- Adding a step that already ends at a complete, locally available
idea preserves all three II.40 fields, whatever its recorded inputs.
This does not assert that the added step is an explanatory cause. -/
def allowStepToCompleteConclusion (D : DerivationBridges N)
    (person : M.Thing) (ps₀ : List M.Idea) (q₀ : M.Idea)
    (scope : N.divineIdeaQuaMind q₀ person) (complete : N.AdequateIdea q₀) :
    DerivationBridges N where
  followsInMind ps q h := D.followsInMind ps q h ∨ (ps = ps₀ ∧ q = q₀ ∧ h = person)
  followsQuaMind ps q h := D.followsQuaMind ps q h ∨ (ps = ps₀ ∧ q = q₀ ∧ h = person)
  b40ScopedDerivation h ps q step inputs :=
    step.elim (fun old => .inl (D.b40ScopedDerivation h ps q old inputs)) Or.inr
  b40ConclusionRemainsInMind h ps q step := by
    rcases step with old | ⟨_,rfl,rfl⟩
    · exact D.b40ConclusionRemainsInMind h ps q old
    · exact scope
  b40IntrinsicMarksPreserved h ps q step mark genuine marks := by
    rcases step with old | ⟨_,rfl,rfl⟩
    · exact D.b40IntrinsicMarksPreserved h ps q old mark genuine marks
    · exact complete mark genuine

end EthicaPartII.DerivationBridges

namespace EthicaClosed.ThroughIIIAgency
open EthicaPartII
variable (F : ThroughIIIAgency)

/-- III.1 tests a realized cause of the effect, not merely a recorded
derivation to an idea whose own realization is the effect. A defective
and a complete accessible idea cannot both be realized traces of one
effect of the same subject in this fixed agency scope. -/
theorem incompleteIdeaCannotTraceEffectOfCompleteIdea
    (h e : F.M.Thing) (r q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seenR : F.N.perceivesOccurrenceIdea h r) (seenQ : F.N.perceivesOccurrenceIdea h q)
    (bad : ¬ F.N.AdequateIdea r) (good : F.N.AdequateIdea q)
    (traceQ : F.agency.causedThroughIdea h q e) :
    ¬ F.agency.causedThroughIdea h r e := by
  intro traceR
  have acts := ((F.III01 h q human actual seenQ).2 e traceQ).1 good
  have suffers := ((F.III01 h r human actual seenR).2 e traceR).2 bad
  exact F.layer.affect.actionAndPassionCannotBeSameEffectInSameScope h e acts suffers

end EthicaClosed.ThroughIIIAgency
