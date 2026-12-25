import Ethica.Closed.FeatureFreedomModel

namespace EthicaClosed.Audit
open EthicaPartI

/-- This is now the same interpretation on which the later sections
instantiate adequacy, intellectual love and restraint. -/
abbrev natureScopedBase : EthicaPartI := featureBase

def natureScopedCore : EthicaPartI.CoreModel := featureCore

theorem scopedI36Realized : natureScopedBase.I36Statement := by
  intro x _
  change Nat at x
  by_cases large : 3 ≤ x
  · exact ⟨occurrenceNext x,.inr ⟨(occurrenceNextPreservesAttribute large).symm,.inr ⟨large,rfl⟩⟩⟩
  · have small : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases small with z | one | two
    · subst x; exact ⟨(1 : Nat),.inl ⟨rfl,by decide⟩⟩
    · subst x; exact ⟨(2 : Nat),.inr ⟨rfl,.inl (.inl ⟨by decide,rfl⟩)⟩⟩
    · subst x; exact ⟨(3 : Nat),.inr ⟨rfl,.inl (.inl ⟨by decide,rfl⟩)⟩⟩

theorem scopedFiniteNatureCannotCross (x y : Nat) (n : x ≠ 0)
    (h : natureScopedBase.EffectFollowsFromNature x y) :
    occurrenceAttribute x = occurrenceAttribute y :=
  h.elim (fun h => False.elim (n h.1)) (fun h => h.1)

theorem scopedActualNatureKeepsMentalEffect :
    natureScopedBase.EffectFollowsFromNature (3 : Nat) (106 : Nat) ∧
    ¬ natureScopedBase.EffectFollowsFromNature (3 : Nat) (4 : Nat) ∧
    ¬ natureScopedBase.EffectFollowsFromNature (3 : Nat) (5 : Nat) := by
  refine ⟨.inr ⟨rfl,.inl (.inr ⟨rfl,rfl⟩)⟩,?_,?_⟩
  · intro edge
    exact (by decide : (2 : Nat) ≠ 1) (scopedFiniteNatureCannotCross 3 4 (by decide) edge)
  · rintro (direct | finite)
    · exact (by decide : (3 : Nat) ≠ 0) direct.1
    · rcases finite.2 with old | next
      · rcases old with step | special
        · exact (by decide : (5 : Nat) ≠ 4) step.2
        · exact (by decide : (5 : Nat) ≠ 106) special.2
      · exact (by decide : (5 : Nat) ≠ 7) next.2

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.natureScopedCore
#print axioms EthicaClosed.Audit.scopedI36Realized
#print axioms EthicaClosed.Audit.scopedFiniteNatureCannotCross
#print axioms EthicaClosed.Audit.scopedActualNatureKeepsMentalEffect
