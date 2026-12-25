import Ethica.EarlyModel

namespace EthicaPartI.Audit

/-- Same two carriers and the same conceptual order as the early extended
    witness. Production goes in the opposite direction. A4 still holds:
    knowledge of the effect depends on knowledge of its cause, while
    the primitive relation for conceiving the thing through another thing
    remains unchanged. No identification of these relations is in Core. -/
def modeProducesSubstance : EthicaPartI := { twoWitness with
  produces c x := c = true ∧ x = false
  causes c _ := c = true
  operative _ c _ := c = true
  dependsForKnowledge _ c := c = true
  includesInKnowledge _ c := c = true
}

theorem modeProducesSubstanceCore : CoreLaws modeProducesSubstance := by
  constructor
  · exact twoWitnessCore.d1
  · exact twoWitnessCore.d2Cross
  · exact twoWitnessCore.d3
  · exact twoWitnessCore.d5
  · exact twoWitnessCore.a1
  · exact twoWitnessCore.a2
  · constructor
    · intro _ _ _ _; trivial
    · intro _ _ no; exact False.elim (no ⟨true,rfl,rfl⟩)
  · intro _ _ h; exact ⟨h,h⟩
  · exact twoWitnessCore.a5
  · exact twoWitnessCore.a6
  · exact twoWitnessCore.a7

def modeProducerCore : CoreModel := ⟨modeProducesSubstance,modeProducesSubstanceCore⟩

theorem i06InModeProducerCore : modeProducerCore.val.I06Statement := by
  intro x y sx sy ne _
  exact ne (sy.1.trans sx.1.symm)

theorem i06cFailsInModeProducerCore : ¬ modeProducerCore.val.I06cStatement := by
  intro h
  exact h false true ⟨rfl,rfl⟩ Bool.noConfusion ⟨rfl,rfl⟩

/-- The source's cited classification holds in the counterinterpretation.
    This ensures the diagnosis is not merely failure to derive it from A1. -/
theorem allActualAreSubstanceOrMode : ∀ x, modeProducerCore.val.Exists x →
    modeProducerCore.val.Substance x ∨ modeProducerCore.val.Mode x := by
  intro x _
  cases x
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨false,⟨rfl,rfl⟩,rfl,rfl⟩

theorem i06cPrimaryGap :
    ∃ S : CoreModel.{0},
      S.val.I06Statement ∧ (∀ x, S.val.Exists x → S.val.Substance x ∨ S.val.Mode x) ∧
      (∀ y x, S.val.produces y x → S.val.causes y (.existence x)) ∧
      (∀ x y, S.val.Substance x → S.val.isAffectionOf y x → S.val.PriorInNature x y) ∧
      ¬ S.val.I06cStatement := by
  refine ⟨modeProducerCore,i06InModeProducerCore,allActualAreSubstanceOrMode,?_,?_,
    i06cFailsInModeProducerCore⟩
  · intro _ _ h; exact h.1
  · intro x y hx h
    exact ⟨h,fun r => Bool.noConfusion (r.1.symm.trans hx.1)⟩

/-- The same counterinterpretation separates A4’s epistemic dependence
    from D3’s concept dependence on the exact disputed occurrence. -/
theorem counterexampleSeparatesKnowledgeAndConcept :
    modeProducerCore.val.dependsForKnowledge (.existence false) true ∧
    ¬ modeProducerCore.val.through false true := by
  exact ⟨rfl,fun r => Bool.noConfusion r.1⟩

#print axioms i06cPrimaryGap
#print axioms counterexampleSeparatesKnowledgeAndConcept

end EthicaPartI.Audit
