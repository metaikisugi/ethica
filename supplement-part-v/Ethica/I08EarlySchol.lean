import Ethica.I08Schol
import Ethica.I29I30Proof
import Ethica.JointFiniteModel

namespace EthicaPartI
variable (M : EthicaPartI)

/-- I.8s1, conditional connector between intrinsic affirmation and
    absence of a limitation. It is not part of D2. -/
def NoPartialDenialInSelfCause : Prop :=
  ∀ x, M.SelfCause x → M.UnlimitedInKind x

def TrueIdeaOfEssence (x : M.Thing) : Prop :=
  ∃ i, M.isTrueIdea i ∧ M.ideatum i = .essence x

namespace Extended
variable (S : ExtendedModel)

theorem I08s1FromIntrinsicAffirmation (h : S.val.val.NoPartialDenialInSelfCause) :
    S.val.val.I08Statement := by
  intro x sx
  have src := I07ViaAliter S x sx
  exact ⟨S.property.b08SubstantialEssenceIsActual x sx src,h x src⟩

/-- Grant the original I.7 reading and the characterization of self-cause.
    The scholium's extra connective is then equivalent to I.8, not an
    independent ground for it. This is an audit, not an added axiom. -/
theorem I08s1ConnectorEquivalentToConclusion :
    S.val.val.NoPartialDenialInSelfCause ↔ S.val.val.I08Statement := by
  refine ⟨I08s1FromIntrinsicAffirmation S,?_⟩
  intro result x self
  exact (result x (S.property.b24SelfCausedThingIsSubstantial x self)).2

/-- CNR 261–269, taking a true idea of this substance's existence as
    the premise posed by the scholium. The invariance of that idea's
    object and the modal realization of conceivable absence are bridges,
    not proofs from A6. I.7 is not used by this route. -/
theorem I08s2ActualTruthRoute (x : S.val.val.Thing) (i : S.val.val.Idea)
    (sx : S.val.val.Substance x) (hi : S.val.val.isTrueIdea i)
    (xIsObject : S.val.val.ideatum i = .existence x) :
    S.val.val.ExistsNecessarily x ∧ S.val.val.SelfCause x := by
  have nec := S.property.b08s2TrueSubstanceIdeaAtExistenceHasInvariableObject x i sx hi xIsObject
  refine ⟨nec,(Core.D1 S.val x).mpr ?_⟩
  intro think
  obtain ⟨w,hw,missing⟩ := S.property.b08s2SubstantialAbsenceConceivableHasCase x sx think
  exact missing (nec w hw)

end Extended

namespace Audit

/-- True ideas of the essence of a mode need not have a currently existing
    individual as their target. The concept of the mode still has a bearer. -/
def nonactualModeWithTrueIdea : EthicaPartI := { infiniteModes with
  existsIn _ x := x = (0 : Nat)
  ideatum _ := .essence (1 : Nat)
}

def nonactualModeWithTrueIdeaCore : CoreModel := ⟨nonactualModeWithTrueIdea,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,(fun x _ => h.a1 x trivial),
    h.a2,h.a3,h.a4,h.a5,(fun _ _ => trivial),h.a7⟩⟩

theorem I08s2NonactualModeIdeaIsCompatibleWithCore :
    ∃ S : CoreModel.{0}, ∃ x,
      S.val.Mode x ∧ ¬ S.val.Exists x ∧ S.val.TrueIdeaOfEssence x ∧
      ∃ y, S.val.Substance y ∧ S.val.through x y :=
  ⟨nonactualModeWithTrueIdeaCore,(1 : Nat),
    ⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (1 : Nat) ≠ 0),rfl⟩,
    (by decide : (1 : Nat) ≠ 0),⟨(),trivial,rfl⟩,(0 : Nat),⟨rfl,rfl⟩,
    (by decide : (1 : Nat) ≠ 0),rfl⟩

end Audit
end EthicaPartI

#print axioms EthicaPartI.Extended.I08s1ConnectorEquivalentToConclusion
#print axioms EthicaPartI.Audit.I08s2NonactualModeIdeaIsCompatibleWithCore

namespace EthicaPartI.Audit

/-- A true idea of a substance's essence is compatible with the
    source Core laws even though that substance's essence does not
    include existence. Truth-of-idea and intrinsic existence are not
    interchangeable. -/
def trueIdeaWithoutIntrinsicSubstantialExistence : EthicaPartI := { infiniteModes with
  essenceInvolvesExistence _ := False
  conceivableNonexistence _ := True
  ideatum _ := .essence (0 : Nat)
}

def trueIdeaWithoutIntrinsicCore : CoreModel :=
  ⟨trueIdeaWithoutIntrinsicSubstantialExistence,by
    have h := infiniteCore
    exact ⟨(fun _ => ⟨False.elim,fun no => no trivial⟩),h.d2Cross,h.d3,h.d5,h.a1,
      h.a2,h.a3,h.a4,h.a5,(fun _ _ => trivial),(fun _ _ f => f)⟩⟩

theorem I08s2TrueIdeaDoesNotForceSelfCauseInCore :
    ∃ S : CoreModel.{0}, ∃ x,
      S.val.Substance x ∧ S.val.TrueIdeaOfEssence x ∧ ¬ S.val.SelfCause x :=
  ⟨trueIdeaWithoutIntrinsicCore,(0 : Nat),⟨rfl,rfl⟩,⟨(),trivial,rfl⟩,id⟩

end EthicaPartI.Audit

#print axioms EthicaPartI.Audit.I08s2TrueIdeaDoesNotForceSelfCauseInCore

#print axioms EthicaPartI.Extended.I08s2ActualTruthRoute
