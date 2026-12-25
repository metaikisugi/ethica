import Ethica.Pure.IdeaCauseAndObject
import Ethica.Pure.ParallelModelAudit

namespace EthicaPure.Audit
open EthicaPartI EthicaPartI.Audit

def nonexclusiveFormalIdeas : SourceModel where
  I := twoBodiesCore
  N := { twoBodiesVocabulary with
    ideaMode i := if (show Bool from i) then (1 : Nat) else (2 : Nat)
    comprehensiveIdeaOf i g := i = (true : Bool) ∧ g = (0 : Nat)
    formalCauseAsAttribute g a target := g = (0 : Nat) ∧
      (a = (1 : Nat) ∨ a = (0 : Nat) ∧ target = .existence (2 : Nat)) }
  II := by
    obtain ⟨d2,d3,d5,d6,a1,a2,a3,a4,a5⟩ := twoBodiesSource.II
    exact ⟨d2,d3,d5,d6,a1,a2,a3,a4,a5⟩

private def II03Registered (S : SourceModel) : Prop :=
  ∀ g, S.I.val.God g → ∃ i, S.N.comprehensiveIdeaOf i g ∧
    S.I.val.ExistsNecessarily (S.N.ideaMode i) ∧ S.I.val.InGod g (S.N.ideaMode i)

private def II05Registered (S : SourceModel) : Prop :=
  ∀ g i, S.I.val.God g → S.I.val.Exists (S.N.ideaMode i) →
    ∃ a, S.I.val.thoughtAttribute a ∧
      S.N.formalCauseAsAttribute g a (.existence (S.N.ideaMode i)) ∧
      ∀ b, b ≠ a → ¬ S.N.formalCauseAsAttribute g b (.existence (S.N.ideaMode i))

theorem positiveComprehensiveExampleDoesNotExcludeOtherFormalCause :
    let S := nonexclusiveFormalIdeas
    II03Registered S ∧ S.I.val.I10Statement ∧ S.I.val.I25cStatement ∧
    S.N.formalCauseAsAttribute (0 : Nat) (1 : Nat) (.existence (S.N.ideaMode true)) ∧
    (∀ a : Nat, a ≠ 1 → ¬ S.N.formalCauseAsAttribute (0 : Nat) a (.existence (S.N.ideaMode true))) ∧
    S.I.val.Mode (S.N.ideaMode false) ∧
    S.N.conceptInvolvesAttribute (S.N.ideaMode false) (1 : Nat) ∧
    ¬ S.N.conceptInvolvesAttribute (S.N.ideaMode false) (0 : Nat) ∧
    S.N.formalCauseAsAttribute (0 : Nat) (0 : Nat) (.existence (S.N.ideaMode false)) ∧
    ¬ II05Registered S := by
  intro S
  refine ⟨?_,(fun _ _ _ _ ⟨_,_,bad⟩ => bad),
    ⟨(0 : Nat),mixedGod,fun _ _ ne => ⟨⟨ne,rfl⟩,(1 : Nat),rfl,⟨ne,rfl⟩,⟨ne,rfl⟩⟩⟩,
    ⟨rfl,.inl rfl⟩,?_,⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (2 : Nat) ≠ 0),rfl⟩,
    rfl,(by decide : (0 : Nat) ≠ 1),⟨rfl,.inr ⟨rfl,rfl⟩⟩,?_⟩
  · intro g hg
    have zero : g = (0 : Nat) := hg.1.1
    exact ⟨(true : Bool),⟨rfl,zero⟩,(fun _ _ => trivial),.inr ⟨by decide,zero⟩⟩
  · intro a different h
    rcases h.2 with same | ⟨_,tag⟩
    · exact different same
    · exact (by decide : (1 : Nat) ≠ 2) (EthicaTarget.existence.inj tag)
  · intro law
    obtain ⟨a,thought,_,exclusive⟩ := law (0 : Nat) (false : Bool) mixedGod trivial
    have aIsOne : a = (1 : Nat) := thought
    exact exclusive (0 : Nat) (fun eq => (by decide : (0 : Nat) ≠ 1) (eq.trans aIsOne))
      ⟨rfl,.inr ⟨rfl,rfl⟩⟩

end EthicaPure.Audit
#print axioms EthicaPure.Audit.positiveComprehensiveExampleDoesNotExcludeOtherFormalCause
