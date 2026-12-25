import Ethica.I08Schol
import Ethica.JointFiniteModel

namespace EthicaPartI.Audit

/-- A same-kind group contains 0 and every positive mode; an actual
    exterior count-reason is named, but its source is a member itself.
    Scope: Core plus the census claims, not Extended. -/
def selfInCensus : EthicaPartI := { infiniteModes with
  sameNatureInKind _ _ _ := True
  explainsKindMultiplicity c _ _ _ := c = (0 : Nat)
}

def selfInCensusCore : CoreModel :=
  ⟨selfInCensus,by
    have h := infiniteCore
    exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i08s2ExternalCensusReasonDoesNotYieldExternalIndividualCause :
    ∃ S : CoreModel.{0}, ∃ k x c size,
      S.val.PluralCensus k x ∧ S.val.ActualCensusReason c k x size ∧
      ¬ S.val.natureDefinitionFixesMultiplicity k x size ∧
      ¬ S.val.reasonInKindNature c k x ∧
      (∀ y, S.val.CensusMember k x y → ∃ d, S.val.causes d (.existence y)) ∧
      ∃ y, S.val.CensusMember k x y ∧
        ¬ (∃ d, d ≠ y ∧ S.val.causes d (.existence y)) := by
  obtain ⟨size,h⟩ := censusHasSize selfInCensus () (0 : Nat)
  refine ⟨selfInCensusCore,(),(0 : Nat),(0 : Nat),size,
    ⟨(0 : Nat),(1 : Nat),⟨trivial,.inr trivial⟩,⟨trivial,.inr trivial⟩,(by decide : (0 : Nat) ≠ 1)⟩,
    ⟨h,rfl⟩,id,id,fun _ _ => ⟨(0 : Nat),rfl⟩,
    (0 : Nat),⟨trivial,.inl rfl⟩,?_⟩
  rintro ⟨d,dne,dc⟩
  exact dne dc

/-- The group-count premises of the scholium have a nonempty witness in
    the simultaneous model, in addition to the unique substance at 0. -/
theorem mixedCensusVerified :
    ∃ c size, finiteAndInfinite.ActualCensusReason c () (3 : Nat) size ∧
      ¬ finiteAndInfinite.reasonInKindNature c () (3 : Nat) ∧
      ∀ y, finiteAndInfinite.CensusMember () (3 : Nat) y →
        c ≠ y ∧ finiteAndInfinite.causes c (.existence y) := by
  apply Extended.I08s2PluralExternalCause mixedExtended () (3 : Nat)
  exact ⟨(3 : Nat),(4 : Nat),⟨trivial,.inl rfl⟩,
    ⟨trivial,.inr ⟨by decide,by decide⟩⟩,(by decide : (3 : Nat) ≠ 4)⟩

#print axioms i08s2ExternalCensusReasonDoesNotYieldExternalIndividualCause
#print axioms mixedCensusVerified
end EthicaPartI.Audit
