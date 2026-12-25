import BridgeRemovalII0708

namespace EthicaPartII.Audit
open EthicaPartI.Audit

/-- The entire tagged law II.7, not just the edge used in II.8, survives
in the two-idea model even though II.8's forward direction fails. -/
theorem ii08DropInclusionDespiteGlobalII07 :
    let M := nonactualEssenceBearer
    let N := essenceWithoutObjectiveInclusion
    M.CoreLaws ∧ N.CoreLaws ∧
    (∀ (c : M.Thing) (t : EthicaTarget M.Thing M.Operation) (i j : M.Idea),
      M.ideatum i = .existence c → M.ideatum j = t →
      (M.causes c t ↔ N.ideaConnection i j)) ∧
    M.God (0 : Nat) ∧ N.comprehensiveIdeaOf false (0 : Nat) ∧
    M.ideatum false = .existence (0 : Nat) ∧ M.ideatum true = .essence (5 : Nat) ∧
    ¬ M.Exists (5 : Nat) ∧
    ¬ ((∃ a, M.AttributeOf a (0 : Nat) ∧ N.formalEssenceInAttribute (5 : Nat) a) ↔
      N.objectiveIncludedIn true false) := by
  have h := nonactualEssencePartIICore
  refine ⟨nonactualEssenceCore.property,
    ⟨h.d2,h.d3,h.d5,h.d6,h.a1,h.a2,h.a3,h.a4,h.a5⟩,?_,mixedGod,⟨rfl,rfl⟩,rfl,rfl,fun no => no rfl,?_⟩
  · intro c t i j ri rj
    cases i with
    | false =>
      have c0 : c = (0 : Nat) := (EthicaTarget.existence.inj ri).symm
      exact ⟨fun _ => rfl,fun _ => .inl c0⟩
    | true => cases ri
  · intro eq
    exact eq.mp ⟨(1 : Nat),rfl,rfl⟩

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.ii08DropInclusionDespiteGlobalII07
