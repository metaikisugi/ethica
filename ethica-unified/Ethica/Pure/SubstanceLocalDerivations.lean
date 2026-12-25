import Ethica.Pure.DivisionAndSubstanceModelAudit
import Ethica.I06cAudit

namespace EthicaPure.Audit
open EthicaPartI EthicaPartI.Audit

/-- Local textual validation only, not a proof from the shared
foundations. I.2/I.3/I.5 are expressly granted, while "produced"
is read as implying a cause of existence, as in CNR 190–191. -/
theorem i06LocallyFollowsWhenProductionIsCausation
    (S : CoreModel) (i02 : S.val.I02Statement) (i03 : S.val.I03Statement)
    (i05 : S.val.I05Statement)
    (read : ∀ y x, S.val.produces y x →
      S.val.Exists y ∧ S.val.Exists x ∧ S.val.causes y (.existence x)) :
    S.val.I06Statement := by
  intro x y sx sy different production
  obtain ⟨ey,ex,cause⟩ := read y x production
  have disjoint : S.val.DisjointAttributes y x := by
    rintro ⟨a,ay,ax⟩
    exact different (i05 y x a ey ex sy sx ay ax)
  exact i03 y x different (i02 y x sy sx disjoint) cause

/-- Check all the printed proposition references for I.12 in the
same nonretaining equal-split example. The retained-nature branch is
not the one used by the counterexample. -/
theorem i12FailsInNonretainingBranchAfterPrintedCitations :
    let M := necessaryButSplitCore.val
    M.I02Statement ∧ M.I05Statement ∧ M.I06Statement ∧ M.I07Statement ∧
    M.I08Statement ∧ M.I10Statement ∧
    M.TwoPartDivision (0 : Nat) (3 : Nat) (4 : Nat) ∧
    M.samePartMagnitude (3 : Nat) (4 : Nat) ∧ ¬ M.I12Statement := by
  intro M
  have audit := equalNonretainingPartsDoNotEntailCessation
  refine ⟨?_,audit.1,?_,audit.2.1,?_,?_,audit.2.2.2.1,audit.2.2.2.2.1,
    audit.2.2.2.2.2.2.2.1⟩
  · intro x y sx sy none
    exact fun _ => none ⟨(0 : Nat),sx.1,sy.1⟩
  · intro x y sx sy different _
    exact different (sy.1.trans sx.1.symm)
  · intro x sx
    refine ⟨trivial,?_⟩
    rintro _ ⟨_,_,kind,_⟩
    exact (by decide : ¬ 3 ≤ (0 : Nat)) (sx.1 ▸ kind.1)
  · intro _ _ _ _ ⟨_,_,bad⟩
    exact bad

/-- I.6's local positive verdict does not validate its first
corollary: the shown witness is a mode, not a second substance. -/
theorem i06MainCanHoldWhileActualForeignModeProducesSubstance :
    modeProducerCore.val.I06Statement ∧ ¬ modeProducerCore.val.I06cStatement :=
  ⟨i06InModeProducerCore,i06cFailsInModeProducerCore⟩

end EthicaPure.Audit
#print axioms EthicaPure.Audit.i06LocallyFollowsWhenProductionIsCausation
#print axioms EthicaPure.Audit.i12FailsInNonretainingBranchAfterPrintedCitations
#print axioms EthicaPure.Audit.i06MainCanHoldWhileActualForeignModeProducesSubstance
