import Ethica.Pure.FiniteCausalChains
import Ethica.Pure.ConcreteModelAudit

namespace EthicaPure.Audit
open EthicaPartI EthicaPartI.Audit

/-- The existing finite influence on existence and the explanation
under a finite modification survive. Only God determines the
actual operation; this coordinate is not the cause-of-existence
relation. -/
def finiteExistenceCauseOnly : EthicaPartI := { finiteAndInfinite with
  determinesThis c _ _ := c = (0 : Nat) }

def finiteExistenceCauseOnlyCore : CoreModel :=
  ⟨finiteExistenceCauseOnly,⟨mixedCore.d1,mixedCore.d2Cross,mixedCore.d3,mixedCore.d5,
    mixedCore.a1,mixedCore.a2,mixedCore.a3,mixedCore.a4,mixedCore.a5,mixedCore.a6,mixedCore.a7⟩⟩

private theorem genuineFinite (x : Nat) (big : 3 ≤ x) :
    finiteExistenceCauseOnly.FiniteDeterminate x := by
  refine ⟨trivial,big,(),x+1,Nat.succ_ne_self x,⟨big,Nat.le_trans big (Nat.le_succ x)⟩,big,rfl⟩

private theorem stableBelowThree (x : Nat) (small : x < 3) :
    finiteExistenceCauseOnly.StableInfiniteEffect x := by
  refine ⟨?_,fun _ _ _ => .inl small,fun _ _ => trivial⟩
  rintro _ ⟨_,_,kind,_⟩
  exact Nat.not_le_of_lt small kind.1

/-- All printed proposition references for I.28's proof are granted
as registered statements, alongside actually occupied finite cases.
The specific finite modification is itself finite and operative and
causes the given occurrence's existence, yet lacks action determination. -/
theorem finiteExistenceCauseDoesNotGiveJointPredecessorAfterI28Citations :
    let M := finiteExistenceCauseOnlyCore.val
    M.I24cStatement ∧ M.I25cStatement ∧ M.I26Statement ∧ M.I21Statement ∧ M.I22Statement ∧
    M.followsUnderModification (1 : Nat) (4 : Nat) (3 : Nat) ∧
    M.causes (4 : Nat) (.existence (3 : Nat)) ∧
    (∃ n p : M.FiniteOperativeState M.actualCase,
      n.val.1 = (3 : Nat) ∧ p.val.1 = (4 : Nat) ∧
      ¬ M.determinesThis p.val.1 n.val.1 n.val.2) ∧
    ¬ M.I28Statement := by
  intro M
  have c24 : M.I24cStatement := by
    intro g x god _ _ _
    exact ⟨.inl god.1.1,id,god.1.1,.inl god.1.1⟩
  have c25 : M.I25cStatement :=
    ⟨(0 : Nat),mixedGod,fun _ _ ne => ⟨⟨ne,rfl⟩,(1 : Nat),rfl,⟨ne,rfl⟩,⟨ne,rfl⟩⟩⟩
  have i26 : M.I26Statement := ⟨(0 : Nat),mixedGod,fun _ _ _ _ _ => rfl,
    fun _ _ _ _ impossible => False.elim (impossible rfl)⟩
  have i21 : M.I21Statement := by
    intro _ _ x _ _ route
    have fixed : x = (1 : Nat) := route
    exact fixed.symm ▸ stableBelowThree 1 (by decide)
  have i22 : M.I22Statement := by
    intro _ _ m x _ _ _ stable route
    rcases route with left | right
    · have fixed : x = (2 : Nat) := left.2
      exact fixed.symm ▸ stableBelowThree 2 (by decide)
    · have big : (3 : Nat) ≤ m := right.2 ▸ Nat.le_trans right.1 (Nat.le_succ _)
      exact False.elim (stable.1 () (genuineFinite m big).2.2.choose_spec)
  let n : M.FiniteOperativeState M.actualCase :=
    ⟨((3 : Nat),()),genuineFinite 3 (by decide),trivial⟩
  let p : M.FiniteOperativeState M.actualCase :=
    ⟨((4 : Nat),()),genuineFinite 4 (by decide),trivial⟩
  refine ⟨c24,c25,i26,i21,i22,.inr ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩,
    ⟨n,p,rfl,rfl,(by decide : (4 : Nat) ≠ 0)⟩,?_⟩
  intro all
  obtain ⟨chain,_,prev⟩ := all M.actualCase trivial n
  have zero : (chain 1).val.1 = (0 : Nat) := (prev 0).2.2
  have above : (3 : Nat) ≤ (chain 1).val.1 := (chain 1).property.1.2.1
  exact (by decide : ¬ 3 ≤ (0 : Nat)) (zero ▸ above)

end EthicaPure.Audit
#print axioms EthicaPure.Audit.finiteExistenceCauseDoesNotGiveJointPredecessorAfterI28Citations
