import Ethica.Closed.DesireAndIntuitiveOutcomeAudit

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : ThroughIIConstitution)

/-- Exact route data, before deciding how the attribute explains
the particular essence. No assertion of third-kind cognition or
of formal causation qua eternal occurs in this type. -/
def AttributeToEssenceRoute (D : DerivationBridges F.N)
    (content : F.M.Thing → F.M.Attribute → F.M.Idea → Prop)
    (h g x : F.M.Thing) (a : F.M.Attribute) (k q : F.M.Idea) : Prop :=
  F.M.God g ∧ F.M.AttributeOf a g ∧ content g a k ∧
  F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k ∧
  D.followsInMind [k] q h ∧ F.M.ideatum q = .essence x

theorem attributeToEssenceRouteHasAdequateConclusion
    (D : DerivationBridges F.N) (content : F.M.Thing → F.M.Attribute → F.M.Idea → Prop)
    (h g x : F.M.Thing) (a : F.M.Attribute) (k q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (route : F.AttributeToEssenceRoute D content h g x a k q) :
    F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q := by
  obtain ⟨_,_,_,seen,adequate,step,_⟩ := route
  exact F.II40 D h [k] q human actual step (fun p mem =>
    (List.mem_singleton.mp mem).symm ▸ ⟨seen,adequate⟩)
end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.attributeToEssenceRouteHasAdequateConclusion
