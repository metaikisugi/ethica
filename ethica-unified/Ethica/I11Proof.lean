import Ethica.I08ToI10

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- Printed I.11 reductio. Unlike the global existential claim, this
    local step does not use the candidate-existence bridge. -/
theorem I11GivenCandidate (g : S.val.val.Thing) (hg : S.val.val.God g) :
    S.val.val.ExistsNecessarily g := by
  classical
  intro w hw
  apply Classical.byContradiction
  intro notExists
  have conceivable := S.property.b11MissingCaseMakesConceivable g w hg hw notExists
  exact (Core.A7 S.val g conceivable) (I07 S g hg.1)

/-- I.11 as an existential theorem under the separately named
    D6-candidate premise, not a proof of this premise. -/
theorem I11 : S.val.val.I11Statement := by
  obtain ⟨g,hg⟩ := S.property.b11GodCandidate
  exact ⟨g,hg,I11GivenCandidate S g hg⟩

end EthicaPartI.Extended

namespace EthicaPartI.Audit

/-- For a given necessity coordinate, the existential statement and
    D6-inhabitation are equivalent. This is an audit theorem, not an axiom. -/
theorem i11StatementEquivalentToCandidateUnderLocalRoute (M : EthicaPartI)
    (route : ∀ g, M.God g → M.ExistsNecessarily g) :
    M.I11Statement ↔ ∃ g, M.God g := by
  constructor
  · rintro ⟨g,hg,_⟩
    exact ⟨g,hg⟩
  · rintro ⟨g,hg⟩
    exact ⟨g,hg,route g hg⟩

end EthicaPartI.Audit
