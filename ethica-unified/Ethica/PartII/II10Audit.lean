import Ethica.PartII.II09cII10
import Ethica.PartII.InitialModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

private def absentTogether (w : Bool) (x : Nat) : Prop :=
  w = false ∨ (x ≠ 0 ∧ x ≠ 3)

def noIntrinsicSubstantialNecessity : Vocabulary finiteAndInfinite :=
  { firstII with
    intrinsicExists := absentTogether
    intrinsicConceptAvailable := absentTogether }

theorem noIntrinsicSubstantialNecessityCore :
    noIntrinsicSubstantialNecessity.CoreLaws := by
  refine { firstIICore with d2 := ?_, a1 := ?_ }
  · classical
    intro x y
    constructor
    · intro setting w hw
      obtain ⟨present,absent⟩ := setting w hw
      have reverse (h : absentTogether w y) : absentTogether w x :=
        Classical.byContradiction (fun nx => absent nx h)
      exact ⟨⟨reverse,present⟩,⟨reverse,present⟩⟩
    · intro deps w hw
      have h := (deps w hw).1
      exact ⟨h.mpr,fun no yes => no (h.mp yes)⟩
  · intro x h
    have eq : x = (3 : Nat) := h
    subst x
    exact ⟨(firstIICore.a1 _ rfl).1,false,true,trivial,trivial,.inl rfl,
      fun alt => alt.elim Bool.noConfusion (fun both => both.2 rfl)⟩

/-- Full implemented I Extended and II Core can hold while an
    intrinsically contingent human is co-constituted with a Substance.
    Absolute modal existence of the substance is unchanged in this
    countermodel; the extra requirement constrains only intrinsic cases. -/
theorem ii10CoreDoesNotTransportSubstantialNecessity :
    ∃ K : CoreModel mixedExtended, ∃ h s,
      K.val.human h ∧ finiteAndInfinite.Substance s ∧
      finiteAndInfinite.SelfCause s ∧ K.val.EssentialByDoubleDependence s h := by
  refine ⟨⟨noIntrinsicSubstantialNecessity,noIntrinsicSubstantialNecessityCore⟩,
    (3 : Nat),(0 : Nat),rfl,mixedGod.1,EthicaPartI.Extended.I07 mixedExtended _ mixedGod.1,?_⟩
  intro w _
  have eq : absentTogether w (3 : Nat) ↔ absentTogether w (0 : Nat) := by
    simp [absentTogether]
  exact ⟨eq,eq⟩

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.ii10CoreDoesNotTransportSubstantialNecessity
