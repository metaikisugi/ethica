import Ethica.PartII.II01To03
import Ethica.InherenceScope

namespace EthicaPartII.Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

/-- I.14c1 is stated for actual substances. I.7 and B15 discharge
    actuality for an arbitrary substance, not merely for God. -/
theorem ii03EverySubstantialBearerEqGod
    (g d : S.val.val.Thing) (hg : S.val.val.God g)
    (hd : S.val.val.Substance d) : d = g := by
  obtain ⟨_, _, _, only⟩ := EthicaPartI.Extended.I14c1 S
  have existsD := S.property.b08SubstantialEssenceIsActual d hd
    (EthicaPartI.Extended.I07 S d hd)
  have existsG := S.property.b08SubstantialEssenceIsActual g hg.1
    (EthicaPartI.Extended.I07 S g hg.1)
  exact (only d existsD hd).trans (only g existsG hg.1).symm

/-- The same comprehensive idea as in II.3 has exactly one substantial
    locus of inherence. This adds no Part II bridge. -/
theorem II03OnlyInGodAsSubstance
    (g : S.val.val.Thing) (hg : S.val.val.God g) :
    ∃ i, T.val.val.comprehensiveIdeaOf i g ∧
      S.val.val.ExistsNecessarily (T.val.val.ideaMode i) ∧
      ∀ d : S.val.val.Thing,
        (S.val.val.Substance d ∧ S.val.val.InGod d (T.val.val.ideaMode i)) ↔ d = g := by
  obtain ⟨i, full, necessary, isInGod⟩ := II03 S T g hg
  refine ⟨i, full, necessary, ?_⟩
  intro d
  constructor
  · intro locus
    exact ii03EverySubstantialBearerEqGod S g d hg locus.1
  · intro same
    subst d
    exact ⟨hg.1, isInGod⟩

/-- A stronger, untyped reading of InGod needs a bridge. This local
    bridge is explicitly an input, not an axiom of Spinoza or Lean. -/
theorem II03OnlyInGodRawUnderLocusLaw
    (g : S.val.val.Thing) (hg : S.val.val.God g)
    (locusLaw : ∀ (i : S.val.val.Idea) (d : S.val.val.Thing),
      T.val.val.comprehensiveIdeaOf i g →
      S.val.val.InGod d (T.val.val.ideaMode i) → S.val.val.Substance d) :
    ∃ i, T.val.val.comprehensiveIdeaOf i g ∧
      S.val.val.ExistsNecessarily (T.val.val.ideaMode i) ∧
      ∀ d : S.val.val.Thing, S.val.val.InGod d (T.val.val.ideaMode i) ↔ d = g := by
  obtain ⟨i, full, necessary, only⟩ := II03OnlyInGodAsSubstance S T g hg
  refine ⟨i, full, necessary, ?_⟩
  intro d
  constructor
  · intro inh
    exact (only d).mp ⟨locusLaw i d full inh, inh⟩
  · intro eq
    exact ((only d).mpr eq).2

end EthicaPartII.Extended

namespace EthicaPartII.Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

/-- Complete exclusivity for the raw relation under the separately
registered, reusable inherence laws, not a conclusion-specific
hypothesis. The same comprehensive idea and the existence proof of
the original theorem are preserved. -/
theorem II03OnlyInGodWithSharedInherence
    (R : EthicaPartI.SubstantialInherenceLaws S.val.val)
    (g : S.val.val.Thing) (hg : S.val.val.God g) :
    ∃ i, T.val.val.comprehensiveIdeaOf i g ∧
      S.val.val.ExistsNecessarily (T.val.val.ideaMode i) ∧
      ∀ d : S.val.val.Thing, S.val.val.InGod d (T.val.val.ideaMode i) ↔ d = g :=
  II03OnlyInGodRawUnderLocusLaw S T g hg
    (fun _ _ _ contained => R.locusIsSubstance contained)

end EthicaPartII.Extended
#print axioms EthicaPartII.Extended.II03OnlyInGodAsSubstance
#print axioms EthicaPartII.Extended.II03OnlyInGodWithSharedInherence
