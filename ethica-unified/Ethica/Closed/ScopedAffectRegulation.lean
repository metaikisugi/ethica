import Ethica.Closed.AffectOrderAndDetachment

namespace EthicaClosed.ThroughIIIAgency
open EthicaPartIII

variable (F : ThroughIIIAgency)

/-- A numerical measure of resistance has a separate bridge from
a new adequate explanation: the latter alone does not show any
change in the old passion's power. The measure is only used in
the displayed comparison, not to define acts or passions. -/
structure ScopedAffectRegulation where
  pressure : F.M.Thing → F.M.Thing → F.M.Time → Nat
  linkedResponse : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → F.M.Time → Prop
  linkedActiveResponseReducesPressure :
    ∀ h e r s t, F.layer.affect.Suffers h e → F.layer.affect.Acts h r →
      linkedResponse h e r s t → pressure h e t < pressure h e s

theorem V03NoRetroactiveAdequateOrigin (h e : F.M.Thing) (j : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (old : F.layer.affect.Suffers h e)
    (seen : F.N.perceivesOccurrenceIdea h j) (adequate : F.N.AdequateIdea j) :
    ¬ F.agency.causedThroughIdea h j e := by
  intro taken
  have act := ((F.III01 h j human actual seen).2 e taken).1 adequate
  exact F.layer.affect.actionAndPassionCannotBeSameEffectInSameScope h e act old

/-- At the unindexed scope of III.1 the V.3 conversion
hypothesis cannot describe a still-passive, numerically same effect. -/
theorem V03SameEffectConversionExcludesRetainedPassivity
    (U : AdequateAffectUnderstanding F) (h e : F.M.Thing) (i j : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (old : F.layer.affect.Suffers h e)
    (confused : U.confoundedConceptionOf h e i)
    (original : F.agency.causedThroughIdea h i e)
    (seen : F.N.perceivesOccurrenceIdea h j) (adequate : F.N.AdequateIdea j) :
    ¬ U.distinctConceptionOfSameMentalAspect h e i j := by
  intro same
  exact (F.V03 U h e i j human actual confused original same seen adequate).2 old

/-- Scoped regulatory counterpart, not a proof of numerical
identity of the old passion and the new act. -/
theorem V03WithDistinctLinkedResponse (R : F.ScopedAffectRegulation)
    (h e r : F.M.Thing) (i j : F.M.Idea) (s t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h)
    (old : F.layer.affect.Suffers h e)
    (oldOrigin : F.agency.causedThroughIdea h i e)
    (seen : F.N.perceivesOccurrenceIdea h j) (adequate : F.N.AdequateIdea j)
    (newOrigin : F.agency.causedThroughIdea h j r) (linked : R.linkedResponse h e r s t) :
    F.agency.causedThroughIdea h i e ∧ F.layer.affect.Suffers h e ∧
    F.layer.affect.Acts h r ∧ e ≠ r ∧ R.pressure h e t < R.pressure h e s := by
  have act := ((F.III01 h j human actual seen).2 r newOrigin).1 adequate
  have distinct : e ≠ r := by
    intro eq
    exact F.layer.affect.actionAndPassionCannotBeSameEffectInSameScope h r act (eq ▸ old)
  exact ⟨oldOrigin,old,act,distinct,R.linkedActiveResponseReducesPressure h e r s t old act linked⟩

end EthicaClosed.ThroughIIIAgency

#print axioms EthicaClosed.ThroughIIIAgency.V03NoRetroactiveAdequateOrigin
#print axioms EthicaClosed.ThroughIIIAgency.V03WithDistinctLinkedResponse
