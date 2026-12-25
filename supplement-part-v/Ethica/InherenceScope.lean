import Ethica.Statements

namespace EthicaPartI

/-- Explicit shared interpretive completion of the raw registry.
D3 says what a substance is; D5 supplies some locus for a mode.
Neither makes every individual raw "in" link a substantial locus.
These laws should only be used on ontological inherence, not on
membership of a body, idea, or collection in a composite. -/
structure SubstantialInherenceLaws (M : EthicaPartI) : Prop where
  selfLocusIsSubstance : ∀ x, M.inItself x → M.Substance x
  otherLocusIsSubstance : ∀ x d, M.inThing x d → M.Substance d

theorem SubstantialInherenceLaws.locusIsSubstance {M : EthicaPartI}
    (R : SubstantialInherenceLaws M) {d x : M.Thing} (contained : M.InGod d x) :
    M.Substance d := by
  rcases contained with ⟨same,inside⟩ | inside
  · exact same ▸ R.selfLocusIsSubstance x inside
  · exact R.otherLocusIsSubstance x d inside

end EthicaPartI
