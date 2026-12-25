import Ethica.Closed.ReflexiveThought

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M)

/-- On the reading where union says exactly that the existent idea has
its named existence target, no transfer from a first union is needed. -/
theorem II21TagAndActualSufficeForReflectionUnion
    (U : M.Idea → M.Thing → Prop)
    (exactReading : ∀ i x, U i x ↔ (M.ideatum i = .existence x ∧ M.Exists (N.ideaMode i)))
    (i j : M.Idea) (tag : M.ideatum i = .existence (N.ideaMode j))
    (actual : M.Exists (N.ideaMode i)) : U i (N.ideaMode j) :=
  (exactReading i (N.ideaMode j)).mpr ⟨tag,actual⟩

end EthicaPartII
#print axioms EthicaPartII.II21TagAndActualSufficeForReflectionUnion
