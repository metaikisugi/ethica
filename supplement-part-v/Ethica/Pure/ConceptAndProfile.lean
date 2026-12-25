import Ethica.Pure.ParallelOrder

namespace EthicaPure
open EthicaPartI

section
variable (S : CoreModel)

/-- I.3 qualified: a causal production that is also conceptual dependence.
The two coordinates remain visibly distinct. -/
def ConceptualCause (c x : S.val.Thing) : Prop :=
  S.val.causes c (.existence x) ∧ S.val.through x c

theorem i03NoConceptualCauseWithoutSharedFeature (c x : S.val.Thing)
    (none : ¬ S.val.sharesFeature c x) : ¬ ConceptualCause S c x :=
  fun cause => (S.property.a5 c x none).2 cause.2

/-- The knowledge and commonality routes come from different coordinates
of the same event, and not from identifying A4 with A5. -/
theorem i03ConceptualCauseHasCommonalityAndKnowledge (c x : S.val.Thing)
    (cause : ConceptualCause S c x) :
    S.val.sharesFeature c x ∧
      S.val.dependsForKnowledge (.existence x) c ∧ S.val.includesInKnowledge (.existence x) c := by
  have shared : S.val.sharesFeature c x :=
    Classical.byContradiction (fun none => i03NoConceptualCauseWithoutSharedFeature S c x none cause)
  exact ⟨shared,S.property.a4 c (.existence x) cause.1⟩
end

section
variable (M : EthicaPartI)

/-- Observational equivalence, not an extensionality postulate asserting
that objects with the same registered profile are numerically identical. -/
def profileSetoid : Setoid M.Thing where
  r x y := (∀ a, M.AttributeProfile x a ↔ M.AttributeProfile y a) ∧
    (∀ r m s, M.AffectionProfile x r m s ↔ M.AffectionProfile y r m s)
  iseqv := ⟨fun _ => ⟨fun _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩,
    fun h => ⟨fun a => (h.1 a).symm,fun r m s => (h.2 r m s).symm⟩,
    fun h h' => ⟨fun a => (h.1 a).trans (h'.1 a),fun r m s => (h.2 r m s).trans (h'.2 r m s)⟩⟩

def observationalClass (x : M.Thing) : Quotient (profileSetoid M) :=
  Quotient.mk (profileSetoid M) x

private theorem sameTruthIfNoContrast {p q : Prop}
    (same : ¬ ((p ∧ ¬ q) ∨ (q ∧ ¬ p))) : p ↔ q := by
  constructor
  · intro hp
    exact Classical.byContradiction (fun nq => same (.inl ⟨hp,nq⟩))
  · intro hq
    exact Classical.byContradiction (fun np => same (.inr ⟨hq,np⟩))

/-- I.4 at the level of observable classes, an exact discrimination theorem
with the original two kinds of witness. No claim about bare identity. -/
theorem i04DistinctClassIffDiscriminatingProfile (x y : M.Thing) :
    observationalClass M x ≠ observationalClass M y ↔
      M.AttributeContrast x y ∨ M.AffectionContrast x y := by
  constructor
  · intro diff
    apply Classical.byContradiction
    intro noWitness
    apply diff
    apply Quotient.sound
    refine ⟨?_,?_⟩
    · intro a
      exact sameTruthIfNoContrast (fun h => noWitness (.inl ⟨a,h⟩))
    · intro r m s
      exact sameTruthIfNoContrast (fun h => noWitness (.inr ⟨r,m,s,h⟩))
  · intro witness classes
    have same : (profileSetoid M).r x y := Quotient.exact classes
    rcases witness with ⟨a,left | right⟩ | ⟨r,m,s,left | right⟩
    · exact left.2 ((same.1 a).mp left.1)
    · exact right.2 ((same.1 a).mpr right.1)
    · exact left.2 ((same.2 r m s).mp left.1)
    · exact right.2 ((same.2 r m s).mpr right.1)

end
namespace System

/-- Integration of the restricted I.3 and II.7 routes. Neither proof
reclassifies arbitrary causal knowledge as conceptual dependence. -/
theorem taggedConceptualCauseKnowledge (S : System)
    (i j : S.I.val.Idea) (c x : S.I.val.Thing)
    (ri : S.I.val.ideatum i = .existence c)
    (rj : S.I.val.ideatum j = .existence x)
    (edge : S.canonicalIdeaEdge i j) (through : S.I.val.through x c) :
    S.I.val.sharesFeature c x ∧
      S.I.val.dependsForKnowledge (.existence x) c ∧ S.I.val.includesInKnowledge (.existence x) c :=
  i03ConceptualCauseHasCommonalityAndKnowledge S.I c x
    ⟨(S.ii07TaggedCausalOrder i j c (.existence x) ri rj).mp edge, through⟩

end System
end EthicaPure
#print axioms EthicaPure.i03NoConceptualCauseWithoutSharedFeature
#print axioms EthicaPure.i03ConceptualCauseHasCommonalityAndKnowledge
#print axioms EthicaPure.i04DistinctClassIffDiscriminatingProfile
#print axioms EthicaPure.System.taggedConceptualCauseKnowledge
