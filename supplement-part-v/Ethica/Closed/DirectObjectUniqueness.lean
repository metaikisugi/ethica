import Ethica.Closed.ConstitutivePerception

namespace EthicaPartII.Vocabulary
variable {M : EthicaPartI} (N : EthicaPartII.Vocabulary M)

/-- When the primary token is itself unique, the direct object's
    uniqueness has a shorter route, independent of disallowed effects.
    This does not infer token uniqueness from the body sample. -/
theorem II13DirectUniquenessFromUniquePrimary (h b : M.Thing) (j : M.Idea)
    (tag : M.ideatum j = .existence b)
    (onlyPrimary : ∀ i, N.primaryIdeaFor i h → i = j)
    (link : ∀ x, N.directMindObject h x →
      ∃ i, N.primaryIdeaFor i h ∧ M.ideatum i = .existence x) :
    ∀ x, N.directMindObject h x → x = b := by
  intro x direct
  obtain ⟨i,primary,other⟩ := link x direct
  have same : i = j := onlyPrimary i primary
  subst i
  injection other.symm.trans tag

end EthicaPartII.Vocabulary
#print axioms EthicaPartII.Vocabulary.II13DirectUniquenessFromUniquePrimary
