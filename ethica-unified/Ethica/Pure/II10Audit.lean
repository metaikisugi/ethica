import Ethica.Pure.SourceII
import Ethica.I11Proof
import Ethica.PartII.InitialModel

namespace EthicaPure.Audit
open EthicaPartI EthicaPartII EthicaPartI.Audit EthicaPartII.Audit

private def matchedContingency (w : Bool) (x : Nat) : Prop :=
  w = false ∨ (x ≠ 3 ∧ x ≠ 0)

def sameIntrinsicSignature : Vocabulary finiteAndInfinite :=
  { firstII with
    intrinsicExists := matchedContingency
    intrinsicConceptAvailable := matchedContingency }

def ii10Core : SourceModel where
  I := ⟨finiteAndInfinite,mixedCore⟩
  N := sameIntrinsicSignature
  II := by
    refine ⟨?_,firstIICore.d3,firstIICore.d5,firstIICore.d6,?_,
      firstIICore.a2,firstIICore.a3,firstIICore.a4,firstIICore.a5⟩
    · intro x y
      constructor
      · intro law w adm
        obtain ⟨one,notSet⟩ := law w adm
        have inv : matchedContingency w y → matchedContingency w x :=
          fun hy => Classical.byContradiction (fun hx => notSet hx hy)
        exact ⟨⟨inv,one⟩,⟨inv,one⟩⟩
      · intro law w adm
        have e := (law w adm).1
        exact ⟨e.mpr,fun hx hy => hx (e.mp hy)⟩
    · intro h hu
      have hh : h = (3 : Nat) := hu
      subst h
      exact ⟨(by decide : (3 : Nat) ≠ 0),false,true,trivial,trivial,.inl rfl,
        fun h => h.elim Bool.noConfusion (fun absent => absent.1 rfl)⟩

theorem ii10OriginalGapEvenWhenI07 :
    ii10Core.I.val.I07Statement ∧
    ∃ h s, ii10Core.N.human h ∧ ii10Core.I.val.Substance s ∧
      PartII.EssentialByDoubleDependence ii10Core.N s h := by
  refine ⟨EthicaPartI.Extended.I07 mixedExtended,(3 : Nat),(0 : Nat),rfl,⟨rfl,rfl⟩,?_⟩
  intro w _
  have same : matchedContingency w 3 ↔ matchedContingency w 0 := by
    simp [matchedContingency]
  exact ⟨same,same⟩

/-- Even if the substantial bearer is globally necessary, II.A1
    and II.D2 do not synchronize the intrinsic cases with global
    cases. Here the human and the bearer both go absent intrinsically. -/
theorem ii10IntrinsicGapEvenWithI11 :
    ii10Core.I.val.I07Statement ∧
    ii10Core.I.val.ExistsNecessarily (0 : Nat) ∧
    ii10Core.N.intrinsicCaseAdmissible true ∧
    ¬ ii10Core.N.intrinsicExists true (0 : Nat) ∧
    ii10Core.N.EssentialByDoubleDependence (0 : Nat) (3 : Nat) := by
  have no : ¬ matchedContingency true 0 := by simp [matchedContingency]
  exact ⟨EthicaPartI.Extended.I07 mixedExtended,
    EthicaPartI.Extended.I11GivenCandidate mixedExtended (0 : Nat) mixedGod,
    trivial,no,fun w _ => by
      have same : matchedContingency w 3 ↔ matchedContingency w 0 := by
        simp [matchedContingency]
      exact ⟨same,same⟩⟩

end EthicaPure.Audit
#print axioms EthicaPure.Audit.ii10OriginalGapEvenWhenI07
