import Ethica.Closed.IntuitiveAttributeScopeAudit

namespace EthicaClosed.ThroughIIIAgency
open EthicaPartII
variable (F : ThroughIIIAgency)

/-- With the underlying nature relation fixed, supplying new
realization records cannot make an adequate perceived idea cause
an effect that does not follow from the subject's nature. -/
theorem noAdequateTraceOutsideFixedNature
    (h e : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seen : F.N.perceivesOccurrenceIdea h i) (good : F.N.AdequateIdea i)
    (notNatural : ¬ F.M.EffectFollowsFromNature h e) :
    ∀ A : ScopedAgencyLaws F.layer.affect, ¬ A.causedThroughIdea h i e := by
  intro A trace
  let G : ThroughIIIAgency := { F with agency := A }
  exact notNatural (((G.III01 h i human actual seen).2 e trace).1 good).1
end EthicaClosed.ThroughIIIAgency

#print axioms EthicaClosed.ThroughIIIAgency.noAdequateTraceOutsideFixedNature
