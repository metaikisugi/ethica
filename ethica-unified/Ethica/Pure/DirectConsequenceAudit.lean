import Ethica.Pure.AttributeConsequences
import Ethica.Pure.ConcreteModelAudit

namespace EthicaPure.Audit
open EthicaPartI EthicaPartI.Audit

/-- One and the same admissible case has two different moments.
All attributes are present throughout, while direct effect 1 is
absent at the second moment. Modal existence and temporal presence
are not identified. -/
def absentDirectAtOneTime : EthicaPartI := { finiteAndInfinite with
  existsAtTime _ t x := t = (false : Bool) ∨ x ≠ (1 : Nat) }

def absentDirectAtOneTimeCore : CoreModel :=
  ⟨absentDirectAtOneTime,⟨mixedCore.d1,mixedCore.d2Cross,mixedCore.d3,mixedCore.d5,
    mixedCore.a1,mixedCore.a2,mixedCore.a3,mixedCore.a4,mixedCore.a5,mixedCore.a6,mixedCore.a7⟩⟩

theorem directEffectCanEndInOneCaseAfterGrantingI21Citations :
    let M := absentDirectAtOneTimeCore.val
    M.I11Statement ∧ M.I19Statement ∧ M.I20c2Statement ∧
    (∀ g a w t, M.God g → M.AttributeOf a g → M.isCase w → M.attributeHoldsAtTime w t a g) ∧
    M.UnlimitedInKind (1 : Nat) ∧
    M.followsDirectFromAttribute (1 : Nat) (1 : Nat) ∧
    M.existsAtTime M.actualCase false (1 : Nat) ∧
    ¬ M.existsAtTime M.actualCase true (1 : Nat) ∧ ¬ M.I21Statement := by
  intro M
  have unbounded : M.UnlimitedInKind (1 : Nat) := by
    rintro _ ⟨_,_,kind,_⟩
    exact (by decide : ¬ 3 ≤ (1 : Nat)) kind.1
  have absent : ¬ M.existsAtTime M.actualCase true (1 : Nat) :=
    fun h => h.elim Bool.noConfusion (fun h => h rfl)
  refine ⟨⟨(0 : Nat),mixedGod,fun _ _ => trivial⟩,
    (fun _ _ => ⟨(fun _ _ _ => trivial), (fun _ _ _ _ _ => trivial)⟩),
    (fun _ _ _ _ _ _ => ⟨Iff.rfl,fun _ _ => Iff.rfl⟩),
    (fun _ _ _ _ _ _ _ => trivial),unbounded,rfl,.inl rfl,absent,?_⟩
  exact fun i21 => absent ((i21 (0 : Nat) (1 : Nat) (1 : Nat) mixedGod rfl rfl).2.1
    M.actualCase trivial true)

/-- Dual branch: a direct effect that is really limited by 4 and
persists at every time. Use the very same D2 cross-law and Core. -/
def finiteDirectAtAllTimes : EthicaPartI := { finiteAndInfinite with
  existsAtTime _ _ _ := True
  followsDirectFromAttribute _ x := x = (3 : Nat) }

def finiteDirectAtAllTimesCore : CoreModel :=
  ⟨finiteDirectAtAllTimes,⟨mixedCore.d1,mixedCore.d2Cross,mixedCore.d3,mixedCore.d5,
    mixedCore.a1,mixedCore.a2,mixedCore.a3,mixedCore.a4,mixedCore.a5,mixedCore.a6,mixedCore.a7⟩⟩

theorem directDurableEffectCanBeFiniteAfterGrantingI21Citations :
    let M := finiteDirectAtAllTimesCore.val
    M.I11Statement ∧ M.I19Statement ∧ M.I20c2Statement ∧
    M.followsDirectFromAttribute (1 : Nat) (3 : Nat) ∧ M.FiniteInKind () (3 : Nat) ∧
    M.EndlesslyDurable (3 : Nat) ∧ ¬ M.I21Statement := by
  intro M
  have limiter : M.FiniteInKind () (3 : Nat) :=
    ⟨(4 : Nat),(by decide : (4 : Nat) ≠ 3),⟨by decide,by decide⟩,by decide,rfl⟩
  have duration := i21DurationSubproofOnAbsoluteBase M (0 : Nat) (1 : Nat) (3 : Nat)
     (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
  refine ⟨⟨(0 : Nat),mixedGod,fun _ _ => trivial⟩,
    (fun _ _ => ⟨(fun _ _ _ => trivial),(fun _ _ _ _ _ => trivial)⟩),
    (fun _ _ _ _ _ _ => ⟨Iff.rfl,fun _ _ => Iff.rfl⟩),rfl,limiter,duration,?_⟩
  exact fun i21 => (i21 (0 : Nat) (1 : Nat) (3 : Nat) mixedGod rfl rfl).1 () limiter

end EthicaPure.Audit
#print axioms EthicaPure.Audit.directEffectCanEndInOneCaseAfterGrantingI21Citations
#print axioms EthicaPure.Audit.directDurableEffectCanBeFiniteAfterGrantingI21Citations
