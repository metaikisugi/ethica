import Ethica.Pure.ExistenceExplanation

namespace EthicaPure
open EthicaPartI
variable (S : CoreModel)

/-- The second half of I.26 really follows by contraposition from its
first, for the same God, operation, and case. This isolated sequent
does not import a proof of the missing first premise. -/
theorem i26SecondHalfFromFirst (g : S.val.Thing)
    (first : ∀ w x o, S.val.isCase w → S.val.DeterminateIn w x o →
      S.val.determinesThis g x o) :
    ∀ w x o, S.val.isCase w → ¬ S.val.determinesThis g x o →
      ¬ (S.val.determinesThis x x o ∧ S.val.DeterminateIn w x o) :=
  fun w x o valid notByGod self => notByGod (first w x o valid self.2)

/-- The exact source-axiom route: while the determinate cause is
given for the operation at the relevant case, the operation cannot
be absent there. No persistence into a different case is assumed. -/
theorem i27CannotUndoWhileCauseIsGiven (w : S.val.Case) (g x : S.val.Thing)
    (o : S.val.Operation) (given : S.val.Given w g (.operation x o)) :
    ¬ S.val.SuccessfullyUndoes w x o :=
  fun undo => undo.2 (S.property.a3.1 w g (.operation x o) given)

/-- During an attempt to undo, the precise consistency criterion is
some determinate cause at that case, not merely a named determiner.
This also distinguishes a failed attempt from never trying. -/
theorem i27FailedAttemptIffOperativeCause (w : S.val.Case) (x : S.val.Thing)
    (o : S.val.Operation) (attempt : S.val.attemptsToUndoDetermination w x o) :
    ¬ S.val.SuccessfullyUndoes w x o ↔ ∃ c, S.val.Given w c (.operation x o) := by
  constructor
  · intro fails
    have occurs : S.val.DeterminateIn w x o :=
      Classical.byContradiction (fun h => fails ⟨attempt,h⟩)
    exact (obtainingIffSomeDeterminateCause S w (.operation x o)).mp occurs
  · rintro ⟨c,active⟩
    exact i27CannotUndoWhileCauseIsGiven S w c x o active

end EthicaPure
