import Ethica.I29I30Proof
import Ethica.I16Model

namespace EthicaPartI.Audit

def sameOrderDifferentExistence : EthicaPartI := { infiniteModes with
  existsIn w x := w = (false : Bool) ∨ x ≠ (1 : Nat)
}

def contingencyCore : CoreModel := ⟨sameOrderDifferentExistence,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,fun x _ => h.a1 x trivial,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i29SameOrderDoesNotFixExistenceInCore :
    ∃ S : CoreModel.{0}, S.val.I11Statement ∧ ¬ S.val.I29Statement := by
  refine ⟨contingencyCore,⟨(0 : Nat),infiniteGod,fun _ _ => .inr (by decide : (0 : Nat) ≠ 1)⟩,?_⟩
  rintro ⟨g,_,all⟩
  rcases ((all (1 : Nat) (.inl rfl) false true trivial trivial trivial).1).mp (.inl rfl) with impossible | impossible
  · exact Bool.noConfusion impossible
  · exact impossible rfl

def unattributedIdea : EthicaPartI := { infiniteModes with ideaUnderAttribute _ _ := False }

def unattributedIdeaCore : CoreModel := ⟨unattributedIdea,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i30AttributeGapEvenWhenI14AndI15 :
    ∃ S : CoreModel.{0}, S.val.I14Statement ∧ S.val.I15Statement ∧ ¬ S.val.I30Statement := by
  refine ⟨unattributedIdeaCore,Extended.I14 infiniteExtended,Extended.I15 infiniteExtended,?_⟩
  rintro ⟨g,hg,all⟩
  obtain ⟨_,_,bad,_⟩ := all (1 : Nat) () rfl trivial
  exact bad

#print axioms i29SameOrderDoesNotFixExistenceInCore
#print axioms i30AttributeGapEvenWhenI14AndI15
end EthicaPartI.Audit
