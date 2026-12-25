import Ethica.I26I27Audit
import Ethica.Pure.OperativeOrder
import Ethica.Pure.DeterminateOperationsModelAudit

namespace EthicaPure.Audit
open EthicaPartI EthicaPartI.Audit

theorem sameOrderLabelYetDifferentOperativeInputs :
    let S := changesOperationCore
    S.val.sameDivineOrder false true ∧
    ∃ c, S.val.Given false c (.operation (1 : Nat) ()) ∧
      ¬ S.val.Given true c (.operation (1 : Nat) ()) := by
  intro S
  exact ⟨trivial,i33DifferentOperationRequiresDifferentOperativeInput S false true (1 : Nat) ()
    rfl Bool.noConfusion⟩

/-- Keep the same determiner and operative cases as before, but an
    undo is attempted only where the operation actually obtains. -/
def asymmetricallyAttempted : EthicaPartI := { changesOperationCase with
  attemptsToUndoDetermination (w : Bool) _ _ := w = false
}

def asymmetricAttemptCore : CoreModel :=
  ⟨asymmetricallyAttempted,by
    have h := changesOperationCore.property
    exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem asymmetricAttemptStillSatisfiesI26I27 :
    asymmetricallyAttempted.I26Statement ∧ asymmetricallyAttempted.I27Statement := by
  have first : ∀ w x o, asymmetricallyAttempted.isCase w →
      asymmetricallyAttempted.DeterminateIn w x o →
      asymmetricallyAttempted.determinesThis (0 : Nat) x o := fun _ _ _ _ _ => rfl
  exact ⟨⟨(0 : Nat),EthicaPartI.Audit.infiniteGod,first,
    i26SecondHalfFromFirst asymmetricAttemptCore (0 : Nat) first⟩,
    fun _ _ _ _ _ _ _ undo => undo.2 undo.1⟩

/-- Same actual object and same order label in both cases. I.27
    is not a vacuous global theorem here: an actual undo is tried
    and fails in the first case. This does not force the operation
    in the unattempted case. -/
theorem i29AndI33FailEvenWithI26I27OneActualAttempt :
    asymmetricallyAttempted.I26Statement ∧ asymmetricallyAttempted.I27Statement ∧
    asymmetricallyAttempted.sameDivineOrder false true ∧
    asymmetricallyAttempted.existsIn false (1 : Nat) ∧
    asymmetricallyAttempted.existsIn true (1 : Nat) ∧
    asymmetricallyAttempted.attemptsToUndoDetermination false (1 : Nat) () ∧
    ¬ asymmetricallyAttempted.SuccessfullyUndoes false (1 : Nat) () ∧
    ¬ asymmetricallyAttempted.attemptsToUndoDetermination true (1 : Nat) () ∧
    asymmetricallyAttempted.DeterminateIn false (1 : Nat) () ∧
    ¬ asymmetricallyAttempted.DeterminateIn true (1 : Nat) () ∧
    ¬ asymmetricallyAttempted.I29Statement ∧ ¬ asymmetricallyAttempted.I33Statement := by
  obtain ⟨i26,i27⟩ := asymmetricAttemptStillSatisfiesI26I27
  have late : ¬ asymmetricallyAttempted.DeterminateIn true (1 : Nat) () := Bool.noConfusion
  exact ⟨i26,i27,trivial,trivial,trivial,rfl,fun u => u.2 rfl,Bool.noConfusion,rfl,late,
    (fun ⟨_,_,all⟩ => late (((all (1 : Nat) trivial false true trivial trivial trivial).2 ()).1.mp rfl)),
    (fun ⟨_,_,all⟩ => late ((((all false true trivial trivial).2 (1 : Nat) trivial).2 ()).mp rfl))⟩

/-- Conversely an unchanging operation does not pin down one cause.
    The same I.29 and I.33 outcomes can coexist with the fixed target's
    unique operative cause changing from God 0 to finite cause 1. -/
theorem i29AndI33HoldWhileFixedTargetsCauseChanges :
    EthicaPartI.Audit.switchingOperationCause.I29Statement ∧
    EthicaPartI.Audit.switchingOperationCause.I33Statement ∧
    EthicaPartI.Audit.switchingOperationCause.Given false (0 : Nat) (.operation (2 : Nat) ()) ∧
    EthicaPartI.Audit.switchingOperationCause.Given true (1 : Nat) (.operation (2 : Nat) ()) ∧
    ¬ EthicaPartI.Audit.switchingOperationCause.Given true (0 : Nat) (.operation (2 : Nat) ()) := by
  obtain ⟨_,i27,_,early,late,notSame,_⟩ := i27HoldsWithDifferentOperativeAgent
  change switchingOperationCause.I29Statement ∧ switchingOperationCause.I33Statement ∧ _
  refine ⟨⟨(0 : Nat),infiniteGod,?_⟩,⟨(0 : Nat),infiniteGod,?_⟩,early,late,notSame⟩
  · intro x _ w v hw _ _
    exact ⟨Iff.rfl,fun o => ⟨Iff.rfl,i27 (0 : Nat) w x o infiniteGod hw⟩⟩
  · intro _ _ _ _
    exact ⟨trivial,fun _ _ => ⟨Iff.rfl,fun _ => Iff.rfl⟩⟩

/-- The exact local transport test permits the endpoints to use
    different witnesses. No condition is put on a named agent. -/
theorem i29OperationIffCauseTransport (S : CoreModel)
    (w v : S.val.Case) (x : S.val.Thing) (o : S.val.Operation) :
    (S.val.DeterminateIn w x o ↔ S.val.DeterminateIn v x o) ↔
      ((∀ c, S.val.Given w c (.operation x o) → ∃ d, S.val.Given v d (.operation x o)) ∧
       (∀ d, S.val.Given v d (.operation x o) → ∃ c, S.val.Given w c (.operation x o))) := by
  rw [i29OneOperationInvariantIffSameSupport S w v x o]
  exact ⟨fun equiv => ⟨fun c active => equiv.mp ⟨c,active⟩,
      fun d active => equiv.mpr ⟨d,active⟩⟩,
    fun pair => ⟨fun ⟨c,active⟩ => pair.1 c active,fun ⟨d,active⟩ => pair.2 d active⟩⟩

end EthicaPure.Audit
#print axioms EthicaPure.Audit.sameOrderLabelYetDifferentOperativeInputs
