import Ethica.Pure.ConceptAndProfile

namespace EthicaPure
open EthicaPartI

variable (S : CoreModel)

/-- The actual conclusion of the last clause of I.2's printed proof.
D3 concerns conceptual involvement, not shared features. -/
theorem i02ConceptualIndependence (x y : S.val.Thing)
    (sx : S.val.Substance x) (sy : S.val.Substance y) (ne : x ≠ y) :
    ¬ S.val.through x y ∧ ¬ S.val.through y x :=
  ⟨fun xy => (S.property.d3 x).mp sx.2 ⟨y,Ne.symm ne,xy⟩,
   fun yx => (S.property.d3 y).mp sy.2 ⟨x,ne,yx⟩⟩

/-- The proposed I.2 extra law exactly restates the unproved claim
over D3. It is not an independent explanation of commonality. -/
theorem i02ExactBridgeEquivalent :
    S.val.I02Statement ↔
      (∀ x y, S.val.Substance x → S.val.Substance y →
        S.val.DisjointAttributes x y → S.val.sharesFeature x y →
        ∃ z, z ≠ x ∧ S.val.through x z) := by
  constructor
  · intro h x y sx sy disjoint shared
    exact False.elim (h x y sx sy disjoint shared)
  · intro h x y sx sy disjoint shared
    exact (S.property.d3 x).mp sx.2 (h x y sx sy disjoint shared)

/-- I.6, in the scope where a productive cause really is also a
conceptual ground of the effect. This excludes conceptual production
by distinct substances, without excluding all causal production. -/
theorem i06NoForeignConceptualCause (c x : S.val.Thing)
    (sc : S.val.Substance c) (sx : S.val.Substance x)
    (ne : c ≠ x) : ¬ ConceptualCause S c x :=
  fun h => (i02ConceptualIndependence S c x sc sx ne).2 h.2

/-- I.6 corollary, alternate route: dropping the source's restriction
to a second substance is valid for this narrower kind of cause. -/
theorem i06cNoForeignConceptualCause (c x : S.val.Thing)
    (sx : S.val.Substance x) (ne : c ≠ x) : ¬ ConceptualCause S c x :=
  fun h => (S.property.d3 x).mp sx.2 ⟨c,ne,h.2⟩

/-- A real foreign productive cause of a substance, if admitted in
this signature, would give both kinds of knowledge relation under
A4 yet cannot provide conceptual dependence under D3. -/
theorem i06cCausalKnowledgeIsNotConceptualDependenceOnSubstances
    (c x : S.val.Thing) (sx : S.val.Substance x) (ne : c ≠ x)
    (cause : S.val.causes c (.existence x)) :
    S.val.dependsForKnowledge (.existence x) c ∧
    S.val.includesInKnowledge (.existence x) c ∧ ¬ S.val.through x c := by
  have know := S.property.a4 c (.existence x) cause
  exact ⟨know.1,know.2,fun through => i06cNoForeignConceptualCause S c x sx ne ⟨cause,through⟩⟩

end EthicaPure
