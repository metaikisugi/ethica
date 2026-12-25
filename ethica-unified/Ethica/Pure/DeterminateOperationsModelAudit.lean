import Ethica.Pure.DeterminateOperations
import Ethica.I16Model

namespace EthicaPure.Audit
open EthicaPartI EthicaPartI.Audit

private def opAllowed (w : Bool) : EthicaTarget Nat Unit → Prop
  | .operation _ _ => w = false
  | _ => True

def changesOperationCase : EthicaPartI := { infiniteModes with
  attemptsToUndoDetermination _ _ _ := True
  operative w c t := c = (0 : Nat) ∧ opAllowed w t
  obtains w t := opAllowed w t }

def changesOperationCore : CoreModel := ⟨changesOperationCase,by
  have h := infiniteCore
  refine ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,?_,h.a4,h.a5,h.a6,h.a7⟩
  exact ⟨fun _ _ _ given => given.2.2,fun _ _ missing t => missing ⟨(0 : Nat),rfl,rfl,t⟩⟩⟩

/-- Unlike the earlier all-operations-absent example, I.26 is
realized at an admissible operation and I.27 fails at another case. -/
theorem i26NonvacuousYetI27Fails :
    let M := changesOperationCore.val
    M.I26Statement ∧ M.DeterminateIn false (1 : Nat) () ∧
      M.determinesThis (0 : Nat) (1 : Nat) () ∧
      M.SuccessfullyUndoes true (1 : Nat) () ∧ ¬ M.I27Statement := by
  intro M
  have first : ∀ w x o, M.isCase w → M.DeterminateIn w x o →
      M.determinesThis (0 : Nat) x o := fun _ _ _ _ _ => rfl
  have undo : M.SuccessfullyUndoes true (1 : Nat) () := ⟨trivial,Bool.noConfusion⟩
  refine ⟨⟨(0 : Nat),infiniteGod,first,i26SecondHalfFromFirst changesOperationCore (0 : Nat) first⟩,
    rfl,rfl,undo,?_⟩
  intro all
  exact all (0 : Nat) true (1 : Nat) () infiniteGod trivial rfl undo

end EthicaPure.Audit
#print axioms EthicaPure.Audit.i26NonvacuousYetI27Fails
