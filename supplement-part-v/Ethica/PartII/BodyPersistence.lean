import Ethica.PartII.BodyMotion

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M} (V : BodyMotion N)

def RestAt (w : M.Case) (t : M.Time) (x : M.Thing) : Prop :=
  V.motionAt w t x = .rest

def MovesAt (w : M.Case) (t : M.Time) (x : M.Thing) : Prop :=
  ∃ n, V.motionAt w t x = .moving n

/-- The corollary's own explanation uses a persistence assumption:
    a body alone is not a sufficient source of a start or a stop.
    It is not an assertion that every change of *speed* stops motion. -/
structure TransitionLaws : Type where
  externalTransition : M.Case → M.Time → M.Time → M.Thing → M.Thing → Prop
  startNeedsExternal : ∀ w t u x, M.isCase w → V.admissibleTime t → V.admissibleTime u →
    N.timeNoLater t u → N.Body x → RestAt V w t x → MovesAt V w u x →
    ∃ y, N.Body y ∧ y ≠ x ∧ externalTransition w t u y x
  stopNeedsExternal : ∀ w t u x, M.isCase w → V.admissibleTime t → V.admissibleTime u →
    N.timeNoLater t u → N.Body x → MovesAt V w t x → RestAt V w u x →
    ∃ y, N.Body y ∧ y ≠ x ∧ externalTransition w t u y x

theorem bodyLemma3c (K : TransitionLaws V)
    (w : M.Case) (t u : M.Time) (x : M.Thing) (hw : M.isCase w)
    (ht : V.admissibleTime t) (hu : V.admissibleTime u) (order : N.timeNoLater t u)
    (bx : N.Body x)
    (isolated : ¬ ∃ y, N.Body y ∧ y ≠ x ∧ K.externalTransition w t u y x) :
    (RestAt V w t x → RestAt V w u x) ∧ (MovesAt V w t x → MovesAt V w u x) := by
  constructor
  · intro initial
    rcases motionOrRest V w u x with last | last
    · exact last
    · exact False.elim (isolated (K.startNeedsExternal w t u x hw ht hu order bx initial last))
  · intro initial
    rcases motionOrRest V w u x with last | last
    · exact False.elim (isolated (K.stopNeedsExternal w t u x hw ht hu order bx initial last))
    · exact last

end EthicaPartII
#print axioms EthicaPartII.bodyLemma3c
