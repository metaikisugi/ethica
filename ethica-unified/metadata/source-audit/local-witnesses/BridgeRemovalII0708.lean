import Ethica.PartII.II08

namespace EthicaPartII.Audit
open EthicaPartI.Audit

/-- The II.7 counterexample falsifies precisely the forward half of the
registered tagged biconditional. The reverse bridge is valid everywhere
in this same model; I Extended and II Core are retained. -/
theorem ii07TaggedDropForwardDespiteReverse :
    ∃ N : CoreModel mixedExtended,
      (∀ (c : mixedExtended.val.val.Thing)
        (t : EthicaTarget mixedExtended.val.val.Thing mixedExtended.val.val.Operation)
        (i j : mixedExtended.val.val.Idea),
        mixedExtended.val.val.ideatum i = .existence c →
        mixedExtended.val.val.ideatum j = t →
        N.val.ideaConnection i j → mixedExtended.val.val.causes c t) ∧
      ¬ (∀ (c : mixedExtended.val.val.Thing)
        (t : EthicaTarget mixedExtended.val.val.Thing mixedExtended.val.val.Operation)
        (i j : mixedExtended.val.val.Idea),
        mixedExtended.val.val.ideatum i = .existence c →
        mixedExtended.val.val.ideatum j = t →
        (mixedExtended.val.val.causes c t ↔ N.val.ideaConnection i j)) := by
  refine ⟨⟨trueCausationNoIdeaConnection,noIdeaConnectionCore⟩,?_,?_⟩
  · intro _ _ _ _ _ _ empty
    exact False.elim empty
  · intro both
    exact (both (0 : Nat) (.existence (0 : Nat)) () () rfl rfl).mp (.inl rfl)

theorem nonactualEssencePartIICore : modelOfNonactualEssence.CoreLaws := by
  refine ⟨firstIICore.d2,?_,firstIICore.d5,firstIICore.d6,
    firstIICore.a1,firstIICore.a2,?_,?_,?_⟩
  · intro _ _ h; exact h.1
  · refine ⟨(fun _ _ h => ⟨false,.inl h.2,h.1,rfl⟩),false,(1 : Nat),.inr rfl,?_⟩
    intro _ h
    exact (by decide : (1 : Nat) ≠ 3) h.2
  · exact ⟨(3 : Nat),(3 : Nat),(4 : Nat),(5 : Nat),rfl,(by decide : (3 : Nat) ≠ 5),
      (by decide : (4 : Nat) ≠ 5),⟨rfl,rfl,.inl rfl⟩,⟨rfl,rfl,.inr rfl⟩⟩
  · intro _ x _ _ seen
    have eq : x = (3 : Nat) := seen.2
    subst x
    exact .inl ⟨⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (3 : Nat) ≠ 0),rfl⟩,
      (0 : Nat),(1 : Nat),mixedGod,rfl,rfl,⟨(by decide : (3 : Nat) ≠ 0),rfl⟩,
      ⟨(by decide : (3 : Nat) ≠ 0),rfl⟩⟩

def essenceWithoutObjectiveInclusion : Vocabulary nonactualEssenceBearer :=
  { modelOfNonactualEssence with objectiveIncludedIn _ _ := False }

def objectiveWithoutFormalContainment : Vocabulary nonactualEssenceBearer :=
  { modelOfNonactualEssence with formalEssenceInAttribute _ _ := False }

/-- The two II.8 bridges serve different purposes. With the same I Core,
II Core, nonactual target, tags, and local II.7 edge, deleting either
matching bridge can break the II.8 biconditional in its own direction. -/
theorem ii08BothRemovalDirections :
    let M := nonactualEssenceCore.val
    let g : M.Thing := (0 : Nat)
    let x : M.Thing := (5 : Nat)
    let p := essenceWithoutObjectiveInclusion
    let q := objectiveWithoutFormalContainment
    p.CoreLaws ∧ q.CoreLaws ∧ M.God g ∧
    p.comprehensiveIdeaOf false g ∧ q.comprehensiveIdeaOf false g ∧
    M.ideatum false = .existence g ∧ M.ideatum true = .essence x ∧ ¬ M.Exists x ∧
    (M.causes g (.essence x) ↔ p.ideaConnection false true) ∧
    (M.causes g (.essence x) ↔ q.ideaConnection false true) ∧
    (M.causes g (.essence x) ↔ ∃ a, M.AttributeOf a g ∧ p.formalEssenceInAttribute x a) ∧
    (q.objectiveIncludedIn true false ↔ q.ideaConnection false true) ∧
    ¬ ((∃ a, M.AttributeOf a g ∧ p.formalEssenceInAttribute x a) ↔ p.objectiveIncludedIn true false) ∧
    ¬ ((∃ a, M.AttributeOf a g ∧ q.formalEssenceInAttribute x a) ↔ q.objectiveIncludedIn true false) := by
  have h := nonactualEssencePartIICore
  have hp : essenceWithoutObjectiveInclusion.CoreLaws :=
    ⟨h.d2,h.d3,h.d5,h.d6,h.a1,h.a2,h.a3,h.a4,h.a5⟩
  have hq : objectiveWithoutFormalContainment.CoreLaws :=
    ⟨h.d2,h.d3,h.d5,h.d6,h.a1,h.a2,h.a3,h.a4,h.a5⟩
  refine ⟨hp,hq,mixedGod,⟨rfl,rfl⟩,
    ⟨rfl,rfl⟩,rfl,rfl,fun no => no rfl,⟨fun _ => rfl,fun _ => .inl rfl⟩,
    ⟨fun _ => rfl,fun _ => .inl rfl⟩,?_,⟨And.right,fun h => ⟨rfl,h⟩⟩,?_,?_⟩
  · exact ⟨fun _ => ⟨(1 : Nat),rfl,rfl⟩,fun _ => .inl rfl⟩
  · intro both
    exact both.mp ⟨(1 : Nat),rfl,rfl⟩
  · intro both
    obtain ⟨_,_,impossible⟩ := both.mpr ⟨rfl,rfl⟩
    exact impossible

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.ii07TaggedDropForwardDespiteReverse
#print axioms EthicaPartII.Audit.nonactualEssencePartIICore
#print axioms EthicaPartII.Audit.ii08BothRemovalDirections
