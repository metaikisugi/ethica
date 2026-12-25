import Ethica.Pure.CommonSystem

namespace EthicaPure
namespace System

variable (S : System)

/-- The order induced on ideas by the declared target tags. This is a
new defined relation, not an axiom about every N.ideaConnection. -/
def canonicalIdeaEdge (i j : S.I.val.Idea) : Prop :=
  ∃ x, S.I.val.ideatum i = .existence x ∧ S.I.val.causes x (S.I.val.ideatum j)

/-- Source II.7 reconstructed as the order induced by a tagged
representation. Both directions hold, without addition to A4. -/
theorem ii07TaggedCausalOrder
    (i j : S.I.val.Idea) (c : S.I.val.Thing)
    (t : EthicaTarget S.I.val.Thing S.I.val.Operation)
    (ri : S.I.val.ideatum i = .existence c) (rj : S.I.val.ideatum j = t) :
    S.canonicalIdeaEdge i j ↔ S.I.val.causes c t := by
  constructor
  · rintro ⟨x,hx,causal⟩
    have same : x = c := EthicaTarget.existence.inj (hx.symm.trans ri)
    exact rj ▸ (same ▸ causal)
  · intro causal
    exact ⟨c,ri,rj.symm ▸ causal⟩

/-- A4's original epistemic consequence does follow from a canonical
edge. We do not infer causation from a mere knowledge relation. -/
theorem ii07EdgeSuppliesCausalKnowledge
    (i j : S.I.val.Idea) (c : S.I.val.Thing)
    (t : EthicaTarget S.I.val.Thing S.I.val.Operation)
    (ri : S.I.val.ideatum i = .existence c) (rj : S.I.val.ideatum j = t)
    (related : S.canonicalIdeaEdge i j) :
    S.I.val.dependsForKnowledge t c ∧ S.I.val.includesInKnowledge t c :=
  S.I.property.a4 c t ((S.ii07TaggedCausalOrder i j c t ri rj).mp related)

/-- A positive-length finite path. Reflexive reachability is not silently
used to generate a cause at a previously unrelated node. -/
inductive Path {A : Type u} (R : A → A → Prop) : A → A → Prop where
  | one {a b : A} : R a b → Path R a b
  | next {a b c : A} : Path R a b → R b c → Path R a c

private theorem pathMap {A : Type u} {R Q : A → A → Prop}
    (transfer : ∀ a b, R a b → Q a b) {a b : A} :
    Path R a b → Path Q a b := by
  intro seq
  induction seq with
  | one step => exact .one (transfer _ _ step)
  | next _ step ih => exact .next ih (transfer _ _ step)

/-- Nodes of the V.1 comparison are actual paired representations, not
arbitrary objects assumed to have available ideas. An episode may be
finite and modal; body membership is taken from Part II's definition. -/
structure BodilyPresentation (S : System) where
  body : S.I.val.Thing
  idea : S.I.val.Idea
  bodyTyped : PartII.Body S.N body
  represents : S.I.val.ideatum idea = .existence body

def presentedBodilyEdge (p q : BodilyPresentation S) : Prop :=
  S.I.val.causes p.body (.existence q.body)

def presentedMentalEdge (p q : BodilyPresentation S) : Prop :=
  S.canonicalIdeaEdge p.idea q.idea

theorem v01MatchedEdge (p q : BodilyPresentation S) :
    S.presentedMentalEdge p q ↔ S.presentedBodilyEdge p q :=
  S.ii07TaggedCausalOrder p.idea q.idea p.body (.existence q.body) p.represents q.represents

/-- V.1 on the graph of available paired presentations, via the II.7
reconstruction. This proves equivalence of finite chains on the SAME
nodes, not that all bodily intermediates are represented, and not the
absence of cross-attribute influence (III.2). -/
theorem v01FiniteOrderOnPairedPresentations (p q : BodilyPresentation S) :
    Path S.presentedMentalEdge p q ↔ Path S.presentedBodilyEdge p q :=
  ⟨pathMap (fun a b => (S.v01MatchedEdge a b).mp),
   pathMap (fun a b => (S.v01MatchedEdge a b).mpr)⟩

end System
end EthicaPure
#print axioms EthicaPure.System.ii07TaggedCausalOrder
#print axioms EthicaPure.System.ii07EdgeSuppliesCausalKnowledge
#print axioms EthicaPure.System.v01MatchedEdge
#print axioms EthicaPure.System.v01FiniteOrderOnPairedPresentations
