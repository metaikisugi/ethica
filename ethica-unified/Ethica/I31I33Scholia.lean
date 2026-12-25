import Ethica.I32I33Proof
import Ethica.JointFiniteModel

namespace EthicaPartI
variable (M : EthicaPartI)

/-- Only the first reading is in scope of the proposition. Neither
    asserting nor denying a potential intellect is built into the tag. -/
inductive IntellectReading
  | actual | potential

def IntellectUnderReading (x : M.Thing) : IntellectReading → Prop
  | .actual => M.actualIntellect x
  | .potential => M.possibleIntellect x

def NecessaryByEssenceOrCause (w : M.Case) (x : M.Thing) : Prop :=
  M.SelfCause x ∨ ∃ c, M.Given w c (.existence x)

/-- Production impossibility is separate from the absence of an
    external cause of something intrinsically necessary. -/
def ImpossibleByDefinitionOrLackOfCause (w : M.Case) (x : M.Thing) : Prop :=
  M.definitionIsContradictory x ∨
    (¬ M.SelfCause x ∧ ¬ ∃ c, c ≠ x ∧ M.Given w c (.existence x))

def SeenAsContingent (v : M.DefinitionCase) (x : M.Thing) : Prop :=
  ¬ M.seesDefinitionalContradiction v x ∧
    (¬ M.seesDefinitionalConsistency v x ∨
      M.seesDefinitionalConsistency v x ∧ ¬ M.seesCausalOrderFor v x)

namespace Extended
variable (S : ExtendedModel)

theorem I31sActualIntellection :
    ∃ g, S.val.val.NaturaNaturans g ∧
      ∀ x, S.val.val.Exists x → S.val.val.IntellectUnderReading x .actual →
        S.val.val.NaturaNaturata g x ∧ ¬ S.val.val.NaturaNaturans x ∧
        (∀ i, S.val.val.ideaInIntellect i x → S.val.val.advancesKnowledgeOfIntellection i x) := by
  obtain ⟨g,ng,all⟩ := I31 S
  refine ⟨g,ng,?_⟩
  intro x hx act
  obtain ⟨produced,notProducing,_⟩ := all x hx (.inl act)
  exact ⟨produced,notProducing,fun i hi => S.property.b31sUnderstandingContributesToSelfKnowledge x i hx act hi⟩

/-- CNR 1143–1160: the epistemic label can coexist with the fixed
    nature-order of an actual thing. No claim about an arbitrary
    nonactual subject is extracted from I.33's actual-subject clause. -/
theorem I33sNoContingencyInOrderFromIgnorance (v : S.val.val.DefinitionCase)
    (x : S.val.val.Thing) (hx : S.val.val.Exists x)
    (_reading : S.val.val.SeenAsContingent v x) :
    ∀ w, S.val.val.isCase w → S.val.val.existsIn w x := by
  obtain ⟨_,_,order⟩ := I33 S
  intro w hw
  exact ((order S.val.val.actualCase w S.property.b13ActualCaseAdmissible hw).2 x hx).1.mp hx

end Extended

namespace Audit

theorem i33sEpistemicContingencyCompatibleWithNecessity :
    finiteAndInfinite.SeenAsContingent () (3 : Nat) ∧
      finiteAndInfinite.NecessaryByEssenceOrCause false (3 : Nat) ∧
      finiteAndInfinite.ExistsNecessarily (3 : Nat) := by
  have epistemic : finiteAndInfinite.SeenAsContingent () (3 : Nat) :=
    ⟨id,.inl id⟩
  exact ⟨epistemic,.inr ⟨(0 : Nat),.inl rfl,rfl⟩,
    Extended.I33sNoContingencyInOrderFromIgnorance mixedExtended () (3 : Nat) trivial epistemic⟩

end Audit
end EthicaPartI

#print axioms EthicaPartI.Extended.I31sActualIntellection
#print axioms EthicaPartI.Audit.i33sEpistemicContingencyCompatibleWithNecessity
