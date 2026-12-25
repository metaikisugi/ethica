import Ethica.Closed.ParallelChainModel

namespace EthicaClosed.Audit
open EthicaPartI EthicaPartII EthicaPartII.Audit

/-- Porting the old occurrence-to-target assignment does not port the
second bridge of II.9c. The occurrence and its representer are real
in this test; the existence target is fixed by its tag, not arbitrary. -/
theorem parallelOccurrenceHasNoCompatibleCausalTarget :
    parallelEpisode.objectOccurrence (4 : Nat) false ∧
    parallelEpisode.occurrenceRepresentedBy (Sum.inl 3) (4 : Nat) false ∧
    ¬ ∃ y, parallelBase.ideatum (Sum.inl 3) = .existence y ∧
      parallelBase.causes (4 : Nat) (.existence y) := by
  refine ⟨rfl,⟨rfl,rfl⟩,?_⟩
  rintro ⟨y,tag,edge⟩
  have eq : (3 : Nat) = y := EthicaTarget.existence.inj tag
  subst y
  rcases edge with zero | next
  · exact (by decide : (4 : Nat) ≠ 0) zero
  · exact (by decide : (4 : Nat) ≠ 7) next.2

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.parallelOccurrenceHasNoCompatibleCausalTarget
