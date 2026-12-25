import Ethica.PartII.SharedReflectionModel

namespace EthicaOriginalLocal

open EthicaPartI EthicaPartII EthicaPartII.Audit

/-- Actual first/reflexive pair: II.20's finite formal explanation has a
    real witness, and a matched body/reflection predecessor edge in that
    model. A proposed matching of a separate renewal edge still fails. -/
theorem ii20SameFinitePatternDoesNotAlignTheRenewalEdge :
    perceptionBase.ideatum (4 : Nat) = .existence (4 : Nat) ∧
    perceptionBase.ideatum (14 : Nat) = .existence (episodeII.ideaMode (4 : Nat)) ∧
    (∃ p : perceptionBase.Idea,
      perceptionBase.causes (episodeII.ideaMode p) (.existence (episodeII.ideaMode (14 : Nat)))) ∧
    episodeII.ideaConnection (5 : Nat) (4 : Nat) ∧
    episodeII.ideaConnection (15 : Nat) (14 : Nat) ∧
    episodeII.ideaConnection (8 : Nat) (4 : Nat) ∧
    ¬ episodeII.ideaConnection (18 : Nat) (14 : Nat) := by
  obtain ⟨reflects, predecessor⟩ := actualReflectedPrimaryHasFormalPredecessor
  obtain ⟨align, renewal, unmatched⟩ := concreteII20AlignsOneEdgeButNotRenewal
  have bodyStep : episodeII.ideaConnection (5 : Nat) (4 : Nat) :=
    .inr ⟨by decide,.inl rfl⟩
  exact ⟨rfl,reflects,predecessor,bodyStep,align.mp bodyStep,renewal,unmatched⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii20SameFinitePatternDoesNotAlignTheRenewalEdge
