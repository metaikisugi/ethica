import Ethica.PartII.InitialModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

/-- Change the idea carrier while retaining the shared signature and
    all causal/attribute fields on the same individuals. Distinct ideas
    can denote the very same object and have the same formal mode. -/
def duplicateIdeas : EthicaPartI := { finiteAndInfinite with
  Idea := Bool
  advancesKnowledgeOfIntellection _ _ := True
  ideaInIntellect _ _ := True
  ideaUnderAttribute _ _ := True
  isTrueIdea _ := True
  ideatum _ := .existence (0 : Nat)
  agreesWith _ _ := True
}

def duplicateIdeasCore : EthicaPartI.CoreModel :=
  ⟨duplicateIdeas,by
    have h := mixedCore
    exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,
      (fun _ _ => trivial),h.a7⟩⟩

/-- The local II.4 gap is genuine: even a single God and restricted,
    true identical content fail to bound the number of idea tokens.
    The stronger condition that modes are identical is still insufficient
    unless the idea-to-mode assignment is known to separate tokens. -/
theorem ii04SameModeAndObjectDoNotIdentifyIdea :
    ∃ S : EthicaPartI.CoreModel.{0}, S.val.I14c1Statement ∧ S.val.I30Statement ∧
      ∃ g : S.val.Thing, S.val.God g ∧
      ∃ formalMode : S.val.Idea → S.val.Thing, ∃ i j,
        i ≠ j ∧ formalMode i = formalMode j ∧ S.val.ideatum i = S.val.ideatum j ∧
        S.val.isTrueIdea i ∧ S.val.isTrueIdea j ∧ S.val.Mode (formalMode i) ∧
        S.val.ExistsNecessarily (formalMode i) ∧ S.val.InGod g (formalMode i) := by
  refine ⟨duplicateIdeasCore,?_,?_,(0 : Nat),mixedGod,(fun _ => (1 : Nat)),false,true,
    Bool.noConfusion,rfl,rfl,trivial,trivial,?_,(fun _ _ => trivial),?_⟩
  · exact ⟨(0 : Nat),trivial,mixedGod,fun _ _ substantial => substantial.1⟩
  · exact ⟨(0 : Nat),mixedGod,fun _ _ _ _ => ⟨(1 : Nat),rfl,trivial,.inl rfl⟩⟩
  · exact ⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (1 : Nat) ≠ 0),rfl⟩
  · exact .inr ⟨(by decide : (1 : Nat) ≠ 0),rfl⟩
end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.ii04SameModeAndObjectDoNotIdentifyIdea
