import Ethica.PartII.II11II12
import Ethica.PartII.InitialModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def noFinitePrimaryObject : Vocabulary finiteAndInfinite :=
  { firstII with primaryIdeaFor := fun _ h => h = (3 : Nat) }

def noFinitePrimaryObjectExtended : ExtendedModel mixedExtended :=
  ⟨⟨noFinitePrimaryObject,
    ⟨firstIICore.d2, firstIICore.d3, firstIICore.d5, firstIICore.d6, firstIICore.a1, firstIICore.a2, firstIICore.a3, firstIICore.a4, firstIICore.a5⟩⟩,
    ⟨firstIIBridges.b01ThinkingHasAModalWitness, firstIIBridges.b01DifferentThoughtsShareAttribute, firstIIBridges.b02SensedBodyHasAModalWitness, firstIIBridges.b02DifferentExtendedModesShareAttribute, firstIIBridges.b03ThoughtAndNatureConsequencesYieldComprehensiveCandidate, firstIIBridges.b04ComprehensiveIdeaInActualIntellect, firstIIBridges.b04ComprehensiveScopeIsFixed, firstIIBridges.b04SameComprehensiveContentSeparatesIdeaTokens, firstIIBridges.b05ActualFormalIdeaIsAParticularThought, firstIIBridges.b06AssignedAttributeCorrespondsToConcept, firstIIBridges.b06SelfConceivedAttributeExcludesOtherAttributeFromMode, firstIIBridges.b06AttributedModeHasFormalCauseQuaAttribute, firstIIBridges.b06AttributedCauseControlsAttributeOfConcept, firstIIBridges.b07AlignedKnowledgeYieldsIdeaOrder, firstIIBridges.b07IdeaOrderReflectsCausation⟩⟩

theorem noFinitePrimaryObjectHasHumanEssence :
    HumanEssenceBridges noFinitePrimaryObject := by
  constructor
  · intro s ss _ w _
    have eq : s = (0 : Nat) := ss.1
    exact .inr (fun hs => (by decide : (0 : Nat) ≠ 3) (eq.symm.trans hs))
  · intro h _ actual
    exact ⟨h,actual,fun _ _ => ⟨id,fun no => no⟩⟩

/-- II.A1–5, the Part I extended model, the II.1–7 bridges and the
    II.10 repairs all tolerate an actual constitutive idea whose only
    target is a non-finite actual entity. This is not a countermodel
    to II.11 plus its newly registered scoped premises. -/
theorem ii11ActualPrimaryDoesNotForceFiniteTarget :
    noFinitePrimaryObject.human (3 : Nat) ∧
    finiteAndInfinite.Exists (3 : Nat) ∧
    (∃ i, noFinitePrimaryObject.primaryIdeaFor i (3 : Nat) ∧
          finiteAndInfinite.Exists (noFinitePrimaryObject.ideaMode i)) ∧
    ¬ ∃ (i : finiteAndInfinite.Idea) (x : finiteAndInfinite.Thing),
        finiteAndInfinite.ideatum i = .existence x ∧ finiteAndInfinite.FiniteDeterminate x := by
  refine ⟨rfl,trivial,⟨(),rfl,trivial⟩,?_⟩
  rintro ⟨i,x,ri,fx⟩
  have eq : (0 : Nat) = x := EthicaTarget.existence.inj ri
  have invalid : 3 ≤ (0 : Nat) := eq.symm ▸ fx.2.1
  exact (by decide : ¬ 3 ≤ (0 : Nat)) invalid

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.ii11ActualPrimaryDoesNotForceFiniteTarget
