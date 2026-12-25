import Ethica.Pure.SourceIV
import Ethica.PartII.InitialModel

namespace EthicaPure.Audit
open EthicaPartI.Audit EthicaPartII.Audit

def pureFoundationsWitness : EthicaPure.SourceModel where
  I := ⟨finiteAndInfinite,mixedCore⟩
  N := firstII
  II := ⟨firstIICore.d2,firstIICore.d3,firstIICore.d5,firstIICore.d6,
    firstIICore.a1,firstIICore.a2,firstIICore.a3,firstIICore.a4,firstIICore.a5⟩

/-- A nonempty actual human and a distinct God in the same interpretation.
This is not satisfiability of the whole original Ethics. -/
theorem pureFoundationsNontrivial :
    ∃ g h : pureFoundationsWitness.I.val.Thing, g ≠ h ∧
      pureFoundationsWitness.I.val.God g ∧ pureFoundationsWitness.I.val.Exists g ∧
      pureFoundationsWitness.I.val.Exists h ∧ pureFoundationsWitness.N.human h ∧
      ¬ pureFoundationsWitness.I.val.SelfCause h :=
  ⟨(0 : Nat),(3 : Nat),(by decide : (0 : Nat) ≠ 3),mixedGod,trivial,trivial,rfl,
    humanIsNotSelfCaused pureFoundationsWitness (3 : Nat) rfl⟩
end EthicaPure.Audit
#print axioms EthicaPure.Audit.pureFoundationsNontrivial

namespace EthicaPure.Audit
open EthicaPartI.Audit EthicaPartII.Audit
def witnessedSystem : EthicaPure.System where
  toSourceModel := pureFoundationsWitness
  affect := {
    causallyContributes := fun a b => a = b
    clearFromCauseAlone := fun a b => a = b
    effectIn := fun a b => a = b
    isBodilyModificationOf := fun a b => a = b
    ideaOfModification := fun _ _ => True
    capacityAt := fun _ t => if (show Bool from t) then 1 else 0
    supportsExercise := fun a b => a = b
    impedesExercise := fun _ _ => False
    bodilyChangeBetween := fun _ t u => t ≠ u
    preservesTrace := fun a b _ _ => a = b
    preservesImage := fun a b _ _ => a = b
  }
  externallyAttributed _ c e _ := c = e
  enjoyed h e _ := h = e
  saddened _ _ _ := False
  useful h e := h = e
  knowsUtility h e := h = e
  obstruction _ _ _ := False
  knowsObstruction _ _ _ := False

def witnessedSourceIV : EthicaPure.SourceIV where
  toSystem := witnessedSystem
  individual _ := True
  powerRank x := x
  canDestroy c x := c = (show Nat from x) + 1
  a1 x _ := ⟨(show Nat from x) + 1,trivial,Nat.lt_succ_self _,rfl⟩

/-- The registered assumptions coexist with a nontrivial instance
of the main ordered IV.3 route on the same actual human. -/
theorem jointI_II_IVAndRankGap :
    witnessedSourceIV.I.val.Exists (3 : Nat) ∧ witnessedSourceIV.N.human (3 : Nat) ∧
    witnessedSourceIV.canDestroy (4 : Nat) (3 : Nat) ∧
    ¬ witnessedSourceIV.canDestroy (5 : Nat) (3 : Nat) ∧
    (∀ n : Nat, ∃ y, witnessedSourceIV.individual y ∧
      y ≠ (3 : Nat) ∧ witnessedSourceIV.powerRank (3 : Nat) + n < witnessedSourceIV.powerRank y) :=
  ⟨trivial,rfl,rfl,(by decide : ¬ (5 : Nat) = 3 + 1),
    (witnessedSourceIV.iv03UnboundedExternalRank (3 : Nat) trivial).2⟩

end EthicaPure.Audit
#print axioms EthicaPure.Audit.jointI_II_IVAndRankGap
