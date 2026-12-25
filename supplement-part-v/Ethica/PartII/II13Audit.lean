import Ethica.PartII.II13
import Ethica.PartII.InitialModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def nondiagnosticEffect : Vocabulary finiteAndInfinite :=
  { firstII with directMindObject := fun h x => h = (3 : Nat) ∧ (x = (3 : Nat) ∨ x = (4 : Nat)) }

def nondiagnosticEffectCore : CoreModel mixedExtended :=
  ⟨nondiagnosticEffect, ⟨firstIICore.d2,firstIICore.d3,firstIICore.d5,firstIICore.d6,
    firstIICore.a1,firstIICore.a2,firstIICore.a3,firstIICore.a4,firstIICore.a5⟩⟩

/-- II.A5 is a condition on what a human perceives. I.36 cannot by
    itself supply a *perceived* effect of an extra putative object.
    This is a model of Core II and Extended I, not a model of II.12's
    full same-target idea apparatus. -/
theorem ii13I36DoesNotGiveDiagnosticPerception :
    ∃ K : CoreModel mixedExtended, ∃ h b x,
      K.val.human h ∧ K.val.Body b ∧ K.val.directMindObject h b ∧
      K.val.directMindObject h x ∧ x ≠ b ∧ finiteAndInfinite.Exists x ∧
      (∃ y, finiteAndInfinite.EffectFollowsFromNature x y) ∧
      (∀ y, finiteAndInfinite.EffectFollowsFromNature x y → ¬ K.val.sensesOrPerceives h y) := by
  have body : nondiagnosticEffect.Body (3 : Nat) :=
    ⟨⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (3 : Nat) ≠ 0),rfl⟩,
      (0 : Nat),(1 : Nat),mixedGod,rfl,rfl,⟨(by decide : (3 : Nat) ≠ 0),rfl⟩,
      ⟨(by decide : (3 : Nat) ≠ 0),rfl⟩⟩
  refine ⟨nondiagnosticEffectCore,(3 : Nat),(3 : Nat),(4 : Nat),rfl,body,
    ⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,(by decide : (4 : Nat) ≠ 3),trivial,
    EthicaPartI.Extended.I36 mixedExtended _ trivial,?_⟩
  intro y effect perceived
  have y3 : y = (3 : Nat) := perceived.2
  subst y
  rcases effect with root | localStep
  · exact (by decide : (4 : Nat) ≠ 0) root.1
  · exact (by decide : (3 : Nat) ≠ 5) localStep.2

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.ii13I36DoesNotGiveDiagnosticPerception
