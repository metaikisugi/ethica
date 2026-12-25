import Ethica.Closed.DerivationInputAudit

namespace EthicaClosed.ThroughIIIAgency
open EthicaPartII
variable (F : ThroughIIIAgency)

/-- II.5 gives the divine formal cause qua Thought of the mode
of the very idea whose realized effect III.1 attributes adequately
to the human mind. The two typed causal judgments may coexist;
neither is an assertion that the mind is the formal cause qua eternal. -/
theorem divineFormalCauseAndHumanAdequateCauseOfSameMode
    (h g : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (seen : F.N.perceivesOccurrenceIdea h i) (good : F.N.AdequateIdea i)
    (trace : F.agency.causedThroughIdea h i (F.N.ideaMode i)) :
    F.layer.affect.AdequateCause h (F.N.ideaMode i) ∧
      ∃ a, F.M.thoughtAttribute a ∧
        F.N.formalCauseAsAttribute g a (.existence (F.N.ideaMode i)) ∧
        (∀ b, b ≠ a → ¬ F.N.formalCauseAsAttribute g b (.existence (F.N.ideaMode i))) := by
  have acts := ((F.III01 h i human actual seen).2 (F.N.ideaMode i) trace).1 good
  have occ := F.agency.perceptIsActual h i seen
  exact ⟨acts.2,EthicaPartII.Extended.II05 F.layer.toThroughII.I F.layer.toThroughII.II g i hg occ⟩

end EthicaClosed.ThroughIIIAgency

#print axioms EthicaClosed.ThroughIIIAgency.divineFormalCauseAndHumanAdequateCauseOfSameMode
