import Ethica.I12Proof
import Ethica.I11Model

namespace EthicaPartI.Audit

/-- D6, I.7, and I.11 can hold without Core ruling out the claimed
    stronger attribute-to-divisibility relation. Split realization is
    not assumed in this diagnostic; it is a separately registered link. -/
def divisibilityConceived : EthicaPartI := { twoWitnessNat true with
  divisionConceivedThrough _ x := x = false
  ideatum _ := .essence false
}

def divisibilityCore : CoreModel := ⟨divisibilityConceived,by
  have h := twoWitnessNatCore true
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i12NotCoreValidEvenWhenI07I11 :
    ∃ S : CoreModel.{0}, S.val.I07Statement ∧ S.val.I11Statement ∧ ¬ S.val.I12Statement := by
  refine ⟨divisibilityCore,fun _ sx => sx.1,
    ⟨false,twoWitnessNatGod true,fun _ _ => .inl rfl⟩,?_⟩
  intro h
  exact h false (0 : Nat) ⟨rfl,rfl⟩ rfl ⟨rfl,⟨(),trivial,rfl⟩⟩

#print axioms i12NotCoreValidEvenWhenI07I11
end EthicaPartI.Audit
