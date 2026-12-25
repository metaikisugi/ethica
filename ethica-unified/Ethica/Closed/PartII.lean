import Ethica.PartII.II03Exclusivity

namespace EthicaClosed

/-- Coverage of each actual object by an idea with its existence tag.
This is not injectivity or coverage of every possible content. -/
structure ExistenceIdeaCoverage (M : EthicaPartI) : Prop where
  representsActual : ∀ x, M.Exists x → ∃ i, M.ideatum i = .existence x

/-- These are explanatory roles, not disjoint classes of entities.
The same thing can be represented and also act under an attribute. -/
inductive FormalReason (A Target : Type u) where
  | asAttribute : A → FormalReason A Target
  | asRepresented : Target → FormalReason A Target

/-- Attribute mediation for explanations of the formal existence of
modes. This is a disclosed reading of the causal language, not a
consequence of equality of represented things. It says nothing about
whether a represented entity can exercise a separate causal role. -/
structure FormalExplanationLaws {M : EthicaPartI} (N : EthicaPartII.Vocabulary M) where
  explains : M.Thing → FormalReason M.Attribute (EthicaTarget M.Thing M.Operation) →
    M.Thing → Prop
  mediated : ∀ d r x, M.Mode x → explains d r x →
    ∃ a, r = .asAttribute a ∧ N.formalCauseAsAttribute d a (.existence x)
  realize : ∀ d a x, M.Mode x → N.formalCauseAsAttribute d a (.existence x) →
    explains d (.asAttribute a) x

/-- A conservative realization of the explanatory vocabulary on any
Part II vocabulary. This does not certify that the whole package is
jointly inhabited, or that this reading is forced by the Latin. -/
def FormalExplanationLaws.attributeReading {M : EthicaPartI}
    (N : EthicaPartII.Vocabulary M) : FormalExplanationLaws N where
  explains d r x := ∃ a, r = .asAttribute a ∧ N.formalCauseAsAttribute d a (.existence x)
  mediated _ _ _ _ h := h
  realize _ a _ _ h := ⟨a,rfl,h⟩

/-- First increment of the supplemented hierarchy, reusing the same
Part I object and case carriers and the same Part II vocabulary.
The inherence law is declared once on the shared foundations, not
passed as an extra II.3-specific proof input. This does not claim
all remaining Part II premises have been reconciled. -/
structure ThroughII where
  I : EthicaPartI.ExtendedModel
  II : EthicaPartII.ExtendedModel I
  inherence : EthicaPartI.SubstantialInherenceLaws I.val.val
  representation : ExistenceIdeaCoverage I.val.val
  explanation : FormalExplanationLaws II.val.val

namespace ThroughII

theorem II03 (F : ThroughII) (g : F.I.val.val.Thing) (hg : F.I.val.val.God g) :
    ∃ i, F.II.val.val.comprehensiveIdeaOf i g ∧
      F.I.val.val.ExistsNecessarily (F.II.val.val.ideaMode i) ∧
      ∀ d : F.I.val.val.Thing, F.I.val.val.InGod d (F.II.val.val.ideaMode i) ↔ d = g :=
  EthicaPartII.Extended.II03OnlyInGodWithSharedInherence F.I F.II F.inherence g hg

end ThroughII
end EthicaClosed
#print axioms EthicaClosed.ThroughII.II03
