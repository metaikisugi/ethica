import Ethica.I29I30Proof
import Ethica.I16Model

namespace EthicaPartI.Audit

/-- The relational half of D5 uses the very same substantial bearer
    named by 'affections of substance', not a separate existential. -/
theorem i01FromSameBearerReading (S : CoreModel)
    (d5AsRelational : ∀ x s, S.val.Substance s → S.val.isAffectionOf x s →
      x ≠ s ∧ S.val.inThing x s ∧ S.val.through x s) :
    S.val.I01Statement := by
  intro s x substantial affection
  obtain ⟨different,_,forward⟩ := d5AsRelational x s substantial affection
  exact ⟨forward,fun reverse => (Core.D3 S s).mp substantial.2 ⟨x,different,reverse⟩⟩

/-- Keep the original substantial bearer and actual inherence, but
    place conception through a distinct fellow mode. -/
def i01SplitModeBearer : EthicaPartI := { infiniteModes with
  inThing (x y : Nat) := x ≠ (0 : Nat) ∧ (y = 0 ∨ y = x+1)
  through (x y : Nat) := x ≠ (0 : Nat) ∧ y = x+1
}

theorem i01SplitModeBearerCore : CoreLaws i01SplitModeBearer := by
  have d3 : i01SplitModeBearer.D3Text := by
    intro x
    constructor
    · intro zero
      rintro ⟨_,_,nonzero,_⟩
      exact nonzero zero
    · intro no
      apply Classical.byContradiction
      intro hx
      exact no ⟨Nat.succ x, (Nat.ne_of_gt (Nat.lt_succ_self x)), hx, rfl⟩
  refine ⟨infiniteCore.d1,infiniteCore.d2Cross,d3,?_,?_,
    fun x => (d3 x).mpr,infiniteCore.a3,infiniteCore.a4,?_,infiniteCore.a6,infiniteCore.a7⟩
  · intro x
    constructor
    · rintro ⟨_,_,nonzero,_⟩
      exact ⟨Nat.succ x,Nat.ne_of_gt (Nat.lt_succ_self x),⟨nonzero,.inr rfl⟩,⟨nonzero,rfl⟩⟩
    · rintro ⟨_,_,⟨nonzero,_⟩,_⟩
      exact ⟨(0 : Nat),⟨rfl,rfl⟩,nonzero,rfl⟩
  · intro x _
    by_cases zero : x = (0 : Nat)
    · exact .inl zero
    · exact .inr ⟨(0 : Nat),Ne.symm zero,zero,.inl rfl⟩
  · intro _ _ falseFeature
    exact False.elim (falseFeature trivial)

theorem i01WeakD5LeavesPriorityUnderdetermined :
    ∃ S : CoreModel.{0}, ∃ s x, S.val.Exists s ∧ S.val.Exists x ∧
      S.val.Substance s ∧ S.val.isAffectionOf x s ∧
      S.val.inThing x s ∧ ¬ S.val.I01Statement := by
  refine ⟨⟨i01SplitModeBearer,i01SplitModeBearerCore⟩,(0 : Nat),(1 : Nat),trivial,trivial,
    ⟨rfl,rfl⟩,⟨by decide,rfl⟩,⟨by decide,.inl rfl⟩,?_⟩
  intro h
  have bad := (h (0 : Nat) (1 : Nat) ⟨rfl,rfl⟩ ⟨by decide,rfl⟩).1.2
  exact (by decide : (0 : Nat) ≠ 2) bad

/-- The principal statement only classifies actual acts as produced
    and not producing nature. Grant the text's identification as modes. -/
theorem i31ClassificationFromPriorScholium (S : ExtendedModel)
    (asMode : ∀ x, S.val.val.Exists x → S.val.val.ActOfThought x → S.val.val.Mode x) :
    ∃ g, S.val.val.NaturaNaturans g ∧ ∀ x, S.val.val.Exists x →
      S.val.val.ActOfThought x → S.val.val.NaturaNaturata g x ∧ ¬ S.val.val.NaturaNaturans x := by
  obtain ⟨g,source,_,all⟩ := Extended.I29Schol S
  refine ⟨g,source,?_⟩
  intro x hx act
  have mode := asMode x hx act
  exact ⟨all x hx mode,fun h => Extended.ModeCannotBeSubstance S x mode h.1.1⟩

/-- Attribute membership for modifications is distinguished from
    existence in God and from conceiving through God as substance. -/
def i31SpecificAttributeUnfixed : EthicaPartI := { infiniteModes with
  ofAttribute (x a : Nat) := x ≠ (0 : Nat) ∧ a = 2
}

theorem i31SpecificAttributeUnfixedCore : CoreLaws i31SpecificAttributeUnfixed :=
  ⟨infiniteCore.d1,infiniteCore.d2Cross,infiniteCore.d3,infiniteCore.d5,
    infiniteCore.a1,infiniteCore.a2,infiniteCore.a3,infiniteCore.a4,
    infiniteCore.a5,infiniteCore.a6,infiniteCore.a7⟩

theorem i31I15AndI29ScholDoNotFixAttribute :
    ∃ S : CoreModel.{0}, S.val.I15Statement ∧ S.val.I16Statement ∧ S.val.I14c2Statement ∧
      (∃ g, S.val.NaturaNaturans g ∧
        (∀ a, S.val.AttributeOf a g → S.val.NaturaNaturansAttribute g a) ∧
        ∀ x, S.val.Exists x → S.val.Mode x → S.val.NaturaNaturata g x) ∧
      (∀ x, S.val.Exists x → S.val.ActOfThought x → S.val.Mode x) ∧
      ¬ S.val.I31Statement := by
  refine ⟨⟨i31SpecificAttributeUnfixed,i31SpecificAttributeUnfixedCore⟩,
    Extended.I15 infiniteExtended,Extended.I16 infiniteExtended,?_,
    Extended.I29Schol infiniteExtended,?_,?_⟩
  · refine ⟨(0 : Nat),infiniteGod,?_⟩
    intro x _ _
    by_cases atGod : x = (0 : Nat)
    · exact ⟨(0 : Nat),rfl,.inl ⟨atGod,rfl⟩⟩
    · exact ⟨(2 : Nat),rfl,.inr ⟨⟨atGod,rfl⟩,atGod,rfl⟩⟩
  · intro x _ act
    have nonzero : x ≠ (0 : Nat) := by
      intro eq
      subst x
      rcases act with h | h | h | h <;> contradiction
    exact ⟨(0 : Nat),⟨rfl,rfl⟩,nonzero,rfl⟩
  · rintro ⟨g,_,all⟩
    obtain ⟨a,_,isOne,_,isTwo⟩ := (all (1 : Nat) trivial (.inl rfl)).2.2
    exact (by decide : (1 : Nat) ≠ 2) (isOne.symm.trans isTwo)

end EthicaPartI.Audit

#print axioms EthicaPartI.Audit.i01FromSameBearerReading
#print axioms EthicaPartI.Audit.i01WeakD5LeavesPriorityUnderdetermined
#print axioms EthicaPartI.Audit.i31ClassificationFromPriorScholium
#print axioms EthicaPartI.Audit.i31I15AndI29ScholDoNotFixAttribute
