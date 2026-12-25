import Ethica.PartII.II24II25

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M}

/-- This local repair changes explanatory access, not the
inventory of required causes or the bodily organization. -/
def addOneExplanatoryCoordinate (E : ExplanationScope N) (chosen : M.Idea)
    (cause : M.Thing) : ExplanationScope N :=
  { E with availableInIdea := fun i c => E.availableInIdea i c ∨ (i = chosen ∧ c = cause) }

theorem singleRequiredCoordinateSuffices (E : ExplanationScope N) (i : M.Idea)
    (x c : M.Thing) (only : ∀ a, E.requiredToExplain x a → a = c) :
    AdequatelyExplains (addOneExplanatoryCoordinate E i c) i x :=
  fun a required => .inr ⟨rfl,only a required⟩

theorem missingOtherCoordinateSurvives (E : ExplanationScope N) (i : M.Idea)
    (x c d : M.Thing) (required : E.requiredToExplain x d)
    (missing : ¬ E.availableInIdea i d) (ne : d ≠ c) :
    ¬ AdequatelyExplains (addOneExplanatoryCoordinate E i c) i x := by
  intro all
  rcases all d required with old | add
  · exact missing old
  · exact ne add.2

end EthicaPartII
#print axioms EthicaPartII.singleRequiredCoordinateSuffices
#print axioms EthicaPartII.missingOtherCoordinateSurvives
