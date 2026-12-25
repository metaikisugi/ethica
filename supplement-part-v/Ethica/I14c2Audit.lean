import Ethica.I14c2I15
import Ethica.I11Model

namespace EthicaPartI.Audit

/-- Inherence in the only substance does not specify by itself which
    attribute the mode modifies. All source Core conditions survive
    deletion of both typed attribute coordinates. -/
def unattributedBody : EthicaPartI := { twoWitnessNat true with
  representsAttribute _ _ := False
  ofAttribute _ _ := False
}

def unattributedBodyCore : CoreModel := ⟨unattributedBody,by
  have h := twoWitnessNatCore true
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i14c2GapEvenWhenI14 :
    ∃ S : CoreModel.{0}, S.val.I14Statement ∧ S.val.I15Statement ∧
      (∀ x, S.val.Exists x → S.val.SubstanceOrMode x) ∧ ¬ S.val.I14c2Statement := by
  let S := unattributedBodyCore
  have god : S.val.God false := twoWitnessNatGod true
  have actual (x : S.val.Thing) : S.val.Exists x := .inl rfl
  have dep (x : S.val.Thing) :
      S.val.InGod false x ∧ S.val.ConceivedThroughGod false x := by
    cases x
    · exact ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨.inr ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩
  refine ⟨S,⟨false,god,actual false,fun _ _ sx => sx.1,fun _ h => h.elim⟩,
    ⟨false,god,fun _ _ => .inl rfl,fun x _ => dep x,fun x _ => (dep x).2⟩,?_,?_⟩
  · intro x _
    cases x
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨false,⟨rfl,rfl⟩,rfl,rfl⟩
  · rintro ⟨_,_,h⟩
    obtain ⟨_,_,classification⟩ := h true (actual true) (.inl trivial)
    exact classification.elim id And.right

#print axioms i14c2GapEvenWhenI14
end EthicaPartI.Audit
