import Ethica.Pure.OperativeOrderModelAudit

namespace EthicaPure.Audit
open EthicaPartI EthicaPartI.Audit

/-- When there is an attempt, the operative cause prevents it.
This repairs satisfaction of I.27 in the previously checked model
without repairing the same-order invariance claimed by I.29. -/
def sameOrderWithoutOperationInvariance : EthicaPartI := { changesOperationCase with
  attemptsToUndoDetermination w _ _ := w = (false : Bool) }

def sameOrderWithoutOperationInvarianceCore : CoreModel :=
  ⟨sameOrderWithoutOperationInvariance,by
    obtain ⟨d1,d2,d3,d5,a1,a2,a3,a4,a5,a6,a7⟩ := changesOperationCore.property
    exact ⟨d1,d2,d3,d5,a1,a2,a3,a4,a5,a6,a7⟩⟩

theorem operationVariesAfterGrantingAllI29Citations :
    let M := sameOrderWithoutOperationInvarianceCore.val
    M.I11Statement ∧ M.I15Statement ∧ M.I16Statement ∧ M.I21Statement ∧
    M.I24cStatement ∧ M.I26Statement ∧ M.I27Statement ∧
    M.sameDivineOrder false true ∧ M.Exists (1 : Nat) ∧
    M.attemptsToUndoDetermination false (1 : Nat) () ∧
    M.DeterminateIn false (1 : Nat) () ∧ ¬ M.DeterminateIn true (1 : Nat) () ∧
    ¬ M.I29Statement := by
  intro M
  have necessary : M.ExistsNecessarily (0 : Nat) := fun _ _ => trivial
  have i15 : M.I15Statement := by
    refine ⟨(0 : Nat),infiniteGod,necessary,?_,?_⟩
    · intro x _
      by_cases z : x = (0 : Nat)
      · exact ⟨.inl ⟨z,z⟩,.inl ⟨z,z⟩⟩
      · exact ⟨.inr ⟨z,rfl⟩,.inr ⟨z,rfl⟩⟩
    · intro x _
      by_cases z : x = (0 : Nat)
      · exact .inl ⟨z,z⟩
      · exact .inr ⟨z,rfl⟩
  have i16 : M.I16Statement := by
    intro g hg
    exact ⟨fun x hx => ⟨hg.1.1,hx⟩,Nat.succ,fun _ _ eq => Nat.succ.inj eq,
      fun n => ⟨Nat.succ_ne_zero n,hg.1.1,Nat.succ_ne_zero n⟩⟩
  have i21 : M.I21Statement :=
    fun _ _ _ _ _ _ => ⟨fun _ ⟨_,_,bad,_⟩ => bad,fun _ _ _ => trivial,fun _ _ => trivial⟩
  have c24 : M.I24cStatement :=
    fun _ _ god _ _ _ => ⟨god.1.1,id,god.1.1,god.1.1⟩
  have det : ∀ w x o, M.isCase w → M.DeterminateIn w x o →
      M.determinesThis (0 : Nat) x o := fun _ _ _ _ _ => rfl
  have i26 : M.I26Statement := ⟨(0 : Nat),infiniteGod,det,
    i26SecondHalfFromFirst sameOrderWithoutOperationInvarianceCore (0 : Nat) det⟩
  have i27 : M.I27Statement := by
    intro _ w x o _ _ _ undo
    exact undo.2 undo.1
  refine ⟨⟨(0 : Nat),infiniteGod,necessary⟩,i15,i16,i21,c24,i26,i27,trivial,
    trivial,rfl,rfl,Bool.noConfusion,?_⟩
  rintro ⟨_,_,invariant⟩
  have impossible : (true : Bool) = false :=
    ((invariant (1 : Nat) trivial false true trivial trivial trivial).2 ()).1.mp rfl
  contradiction

end EthicaPure.Audit
#print axioms EthicaPure.Audit.operationVariesAfterGrantingAllI29Citations
