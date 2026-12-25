import Ethica.Closed.FormalIdeas

namespace EthicaClosed
open EthicaPartI EthicaPartII

/-- Exact vocabulary-level inputs of the formal II.5 route. No field
    mentions comprehensiveness, equal content or token identity. -/
structure CandidateNeutralIdeaLaws (S : EthicaPartI.ExtendedModel) (N : Vocabulary S.val.val) : Prop where
  classified : ∀ i, S.val.val.Exists (N.ideaMode i) →
    S.val.val.Mode (N.ideaMode i) ∧ N.particularThought (N.ideaMode i)
  thoughtCoordinate : ∀ g, S.val.val.God g → ∃ a,
    S.val.val.AttributeOf a g ∧ S.val.val.thoughtAttribute a ∧
    ∀ x, N.particularThought x → S.val.val.ofAttribute x a
  assignedConcept : ∀ x a, S.val.val.ofAttribute x a → N.conceptInvolvesAttribute x a
  noOtherConcept : ∀ x a, N.conceptInvolvesAttribute x a → S.val.val.AttributeSelfConceived a →
    ∀ b, b ≠ a → ¬ N.conceptInvolvesAttribute x b
  attributeCause : ∀ g a x, S.val.val.God g → S.val.val.AttributeOf a g →
    S.val.val.ofAttribute x a → S.val.val.causes g (.existence x) →
    N.formalCauseAsAttribute g a (.existence x)
  causeGivesConcept : ∀ g a x, N.formalCauseAsAttribute g a (.existence x) →
    N.conceptInvolvesAttribute x a

namespace CandidateNeutralIdeaLaws
variable {S : EthicaPartI.ExtendedModel} {N : Vocabulary S.val.val}

/-- In any actual idea, being the represented target is not a formal
    explanatory role. This does not assert that no entity numerically
    identical to its bearer can be an existence cause. -/
theorem II05ForActualIdea (B : CandidateNeutralIdeaLaws S N) (E : FormalExplanationLaws N)
    (g : S.val.val.Thing) (i : S.val.val.Idea) (god : S.val.val.God g)
    (actual : S.val.val.Exists (N.ideaMode i)) :
    ∃ a, S.val.val.thoughtAttribute a ∧ S.val.val.causes g (.existence (N.ideaMode i)) ∧
      E.explains g (.asAttribute a) (N.ideaMode i) ∧
      (∀ r, E.explains g r (N.ideaMode i) → r = .asAttribute a) ∧
      (∀ d, ¬ E.explains d (.asRepresented (S.val.val.ideatum i)) (N.ideaMode i)) := by
  obtain ⟨mode,thought⟩ := B.classified i actual
  obtain ⟨a,attr,ta,all⟩ := B.thoughtCoordinate g god
  have diff : N.ideaMode i ≠ g := fun eq =>
    EthicaPartI.Extended.ModeCannotBeSubstance S _ mode (eq.symm ▸ god.1)
  have cause := EthicaPartI.Extended.I16c1 S g god (N.ideaMode i)
    (S.property.b18ActualEffectInIntellectScope g (N.ideaMode i) god actual diff)
  have assigned := all _ thought
  have noOther := B.noOtherConcept _ a (B.assignedConcept _ a assigned)
    (EthicaPartI.Extended.I10 S g a god.1 attr)
  refine ⟨a,ta,cause,E.realize g a _ mode (B.attributeCause g a _ god attr assigned cause),?_,?_⟩
  · intro r why
    obtain ⟨b,role,fromB⟩ := E.mediated g r _ mode why
    have eq : b = a := Classical.byContradiction fun diff =>
      noOther b diff (B.causeGivesConcept g b _ fromB)
    exact eq ▸ role
  · intro d why
    obtain ⟨_,role,_⟩ := E.mediated d _ _ mode why
    cases role

end CandidateNeutralIdeaLaws
end EthicaClosed
