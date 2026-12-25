import Ethica.Pure.SubstanceIndependence

namespace EthicaPure
open EthicaPartI
variable (S : CoreModel)

/-- Full two-way consequence of A3. The scope is an obtained result
at a case, not bare ontological existence. -/
theorem obtainingIffSomeDeterminateCause (w : S.val.Case)
    (target : EthicaTarget S.val.Thing S.val.Operation) :
    S.val.obtains w target ↔ ∃ c, S.val.Given w c target := by
  constructor
  · intro result
    exact Classical.byContradiction (fun noCause => S.property.a3.2 w target noCause result)
  · rintro ⟨c,cause⟩
    exact S.property.a3.1 w c target cause

/-- Shared causal-distribution lemma: a determinate explanation for
the obtaining of existence is either the thing itself or distinct. -/
theorem existenceExplanationCases (w : S.val.Case) (x : S.val.Thing)
    (result : S.val.obtains w (.existence x)) :
    S.val.Given w x (.existence x) ∨ ∃ c, c ≠ x ∧ S.val.Given w c (.existence x) := by
  obtain ⟨c,given⟩ := (obtainingIffSomeDeterminateCause S w (.existence x)).mp result
  by_cases same : c = x
  · exact .inl (same ▸ given)
  · exact .inr ⟨c,same,given⟩

/-- I.7's limited causal conclusion using the proved form of I.6c.
Retain the precise outstanding claim: foreign determinate causes
must be conceptual grounds for the particular substance, rather than
silently inserting this identification as a field of A4. -/
theorem i07OwnDeterminateCauseUnderConceptualReading
    (w : S.val.Case) (x : S.val.Thing) (sx : S.val.Substance x)
    (result : S.val.obtains w (.existence x))
    (foreign : ∀ c, c ≠ x → S.val.Given w c (.existence x) → S.val.through x c) :
    S.val.Given w x (.existence x) := by
  rcases existenceExplanationCases S w x result with own | ⟨c,ne,given⟩
  · exact own
  · exact False.elim (i06cNoForeignConceptualCause S c x sx ne
      ⟨given.1,foreign c ne given⟩)

end EthicaPure
