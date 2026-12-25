import Ethica.Closed.OperativeCommonAttribute

namespace EthicaPartIV
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} {A : EthicaPartIII.Vocabulary N}
variable (V : Vocabulary A)

/-- Reconstruction of the missing IV.31 reference, following Akkerman
(1980, p.191 [10]), tested only on an existing finite source.
The conservation relation is kept separate from D1's certainty. -/
def IV31AkkermanReading (preserves : M.Thing → M.Thing → M.Operation → Prop) : Prop :=
  ∀ h x, M.FiniteDeterminate x → ¬ V.Good h x → ¬ V.Bad h x →
    ∀ o, ¬ preserves h x o

/-- Equivalence is entirely within the proposed reading, not a
derivation from the extant fourth-part axiom or definition 1. -/
theorem IV31AkkermanIffPositiveValence (preserves : M.Thing → M.Thing → M.Operation → Prop) :
    IV31AkkermanReading V preserves ↔
    ∀ h x o, M.FiniteDeterminate x → preserves h x o → (V.Good h x ∨ V.Bad h x) := by
  constructor
  · intro law h x o fx consequence
    classical
    by_cases good : V.Good h x
    · exact .inl good
    · by_cases bad : V.Bad h x
      · exact .inr bad
      · exact (law h x fx good bad o consequence).elim
  · intro law h x fx notGood notBad o consequence
    exact (law h x o fx consequence).elim notGood notBad

/-- If conservation carries actual utility, neutrality exclusion
is precisely an epistemic bridge in the non-bad case. Here the
stricter proposed clause is compared on that scope only. -/
theorem IV31AkkermanIffCertaintyWhenNotBad
    (preserves : M.Thing → M.Thing → M.Operation → Prop)
    (naturalUtility : ∀ h x o, M.FiniteDeterminate x → preserves h x o → V.usefulTo h x) :
    IV31AkkermanReading V preserves ↔
    ∀ h x o, M.FiniteDeterminate x → preserves h x o → ¬ V.Bad h x → V.certainlyKnowsUseful h x := by
  constructor
  · intro law h x o fx consequence notBad
    exact (((IV31AkkermanIffPositiveValence V preserves).mp law h x o fx consequence).resolve_right notBad).2
  · intro law h x fx notGood notBad o consequence
    exact notGood ⟨naturalUtility h x o fx consequence,law h x o fx consequence notBad⟩

end EthicaPartIV
#print axioms EthicaPartIV.IV31AkkermanIffPositiveValence
#print axioms EthicaPartIV.IV31AkkermanIffCertaintyWhenNotBad
