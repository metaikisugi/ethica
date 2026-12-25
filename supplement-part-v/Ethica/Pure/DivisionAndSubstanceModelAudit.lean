import Ethica.Pure.DivisionAndSubstance
import Ethica.Pure.ConcreteModelAudit

namespace EthicaPure.Audit
open EthicaPartI EthicaPartI.Audit

/-- Introduce a bare, equal two-component division without making
the concept of the whole depend on either component. -/
def necessaryButSplit : EthicaPartI := { finiteAndInfinite with
  properPartOf p g := g = (0 : Nat) ∧ (p = (3 : Nat) ∨ p = (4 : Nat))
  samePartMagnitude p q := (p = (3 : Nat) ∧ q = (4 : Nat)) ∨ p = q
  divisionConceivedThrough a g := a = (0 : Nat) ∧ g = (0 : Nat)
  ideatum _ := .essence (0 : Nat)
}

def necessaryButSplitCore : CoreModel := ⟨necessaryButSplit,⟨mixedCore.d1,
  mixedCore.d2Cross,mixedCore.d3,mixedCore.d5,mixedCore.a1,mixedCore.a2,
  mixedCore.a3,mixedCore.a4,mixedCore.a5,fun _ _ => trivial,mixedCore.a7⟩⟩

private theorem splitThreeFour : necessaryButSplit.TwoPartDivision (0 : Nat) (3 : Nat) (4 : Nat) := by
  refine ⟨(by decide : (3 : Nat) ≠ 0),(by decide : (4 : Nat) ≠ 0),(by decide : (3 : Nat) ≠ 4),⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,?_,?_⟩
  · rintro ⟨u,up,uq⟩
    rcases up with ep | ⟨bad,_⟩
    · rcases uq with eq | ⟨bad,_⟩
      · exact (by decide : (3 : Nat) ≠ 4) (ep.symm.trans eq)
      · exact (by decide : (4 : Nat) ≠ 0) bad
    · exact (by decide : (3 : Nat) ≠ 0) bad
  · intro r hr
    rcases hr.2 with rp | rq
    · exact .inl ⟨r,.inl rfl,.inl rp⟩
    · exact .inr ⟨r,.inl rfl,.inl rq⟩

theorem equalNonretainingPartsDoNotEntailCessation :
    let M := necessaryButSplitCore.val
    M.I05Statement ∧ M.I07Statement ∧ M.I11Statement ∧
    M.TwoPartDivision (0 : Nat) (3 : Nat) (4 : Nat) ∧
    M.samePartMagnitude (3 : Nat) (4 : Nat) ∧
    ¬ M.sharesWholeNature (3 : Nat) (0 : Nat) ∧
    ¬ M.sharesWholeNature (4 : Nat) (0 : Nat) ∧
    ¬ M.I12Statement ∧ ¬ M.I13Statement := by
  intro M
  refine ⟨fun _ _ _ _ _ x y _ _ => x.1.trans y.1.symm,fun _ sx => sx.1,
    ⟨(0 : Nat),mixedGod,fun _ _ => trivial⟩,splitThreeFour,.inl ⟨rfl,rfl⟩,
    id,id,?_,?_⟩
  · intro noConception
    exact noConception (0 : Nat) (0 : Nat) ⟨rfl,rfl⟩ rfl
      ⟨⟨rfl,rfl⟩,⟨(),trivial,rfl⟩⟩
  · intro indivisible
    exact indivisible (0 : Nat) mixedGod ⟨(3 : Nat),(4 : Nat),splitThreeFour⟩

end EthicaPure.Audit
#print axioms EthicaPure.Audit.equalNonretainingPartsDoNotEntailCessation
