import Ethica.PartII.Core

namespace EthicaPartII

/-- The role type is held fixed when the bodies filling those roles
    change. The same Thing carrier as the rest of Ethics can fill roles.
    A positive exchange coordinate is only a finite audit abstraction;
    mere adjacency and the inherited rate proportions are separate. -/
structure Organization (Thing Role : Type) where
  occupant : Role → Thing
  adjacent : Role → Role → Bool
  rate : Role → Nat
  ratePositive : ∀ r, 0 < rate r

def BodyOrganization (M : EthicaPartI) (Role : Type) :=
  Organization M.Thing Role

namespace Organization
variable {Thing Role : Type}

def SameTypeAtEachRole (kind : Thing → Nat) (old new : Organization Thing Role) : Prop :=
  ∀ r, kind (old.occupant r) = kind (new.occupant r)

def SameRateProportions (old new : Organization Thing Role) : Prop :=
  ∀ r s, old.rate r * new.rate s = new.rate r * old.rate s

def SameUnion (old new : Organization Thing Role) : Prop :=
  (∀ r s, old.adjacent r s = new.adjacent r s) ∧ SameRateProportions old new

/-- This represents the structure thesis of the Definition before L4.
    It is not an assertion of numerical identity of all occupants. -/
def SameForm (old new : Organization Thing Role) : Prop := SameUnion old new

/-- The L4 proof invokes retention of union as a hypothesis. Reading
    "in their place" as merely replacing occupants of the same kinds does
    not allow that line of the proof. -/
theorem lemma4RolePreservingReplacement (kind : Thing → Nat)
    (old new : Organization Thing Role) :
    SameTypeAtEachRole kind old new ∧ SameUnion old new → SameForm old new :=
  And.right

/-- Children retaining their internal form and the children continuing
    to exchange motions in the same proportions are separate conditions. -/
theorem lemma7NestedForm (old new : Organization Thing Role)
    {ChildRole : Type} (childOld childNew : Role → Organization Thing ChildRole)
    (h : SameUnion old new ∧ ∀ r, SameForm (childOld r) (childNew r)) :
    SameForm old new ∧ ∀ r, SameForm (childOld r) (childNew r) := h

/-- A common rescaling of exchange coordinates is sufficient.
    Independent rescalings are not. This is a testable sufficient case
    of the L7 interface condition, not an interpretation of all motion. -/
theorem commonRescalingKeepsInterface (old new : Organization Thing Role)
    (k : Nat) (h : ∀ r, new.rate r = k * old.rate r) :
    SameRateProportions old new := by
  intro r s
  rw [h r, h s]
  ac_rfl

end Organization
namespace BodyAudit
open Organization

private def path (r s : Nat) : Bool :=
  decide ((r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) ∨
    (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1))

private def oldThree : Organization Nat (Fin 3) where
  occupant r := r.val
  adjacent r s := path r.val s.val
  rate _ := 1
  ratePositive _ := by decide

private def newThree : Organization Nat (Fin 3) where
  occupant r := if r.val = 1 then 3 else r.val
  adjacent r s := decide (r ≠ s)
  rate _ := 1
  ratePositive _ := by decide

private def ConnectedWithinTwo (m : Organization Nat (Fin 3)) : Prop :=
  ∀ r s, r = s ∨ m.adjacent r s = true ∨
    ∃ p, m.adjacent r p = true ∧ m.adjacent p s = true

/-- Three roles; one same-kind replacement; connected before and after.
    The added 0–2 link changes the union even with all rates unchanged. -/
theorem lemma4WeakReplacementCounterexample :
    SameTypeAtEachRole (fun _ => 0) oldThree newThree ∧
    oldThree.occupant 1 ≠ newThree.occupant 1 ∧
    ConnectedWithinTwo oldThree ∧ ConnectedWithinTwo newThree ∧
    ¬ SameForm oldThree newThree := by
  refine ⟨(fun _ => rfl),(by decide),?_,?_,?_⟩
  · intro r s
    have fe (z : Fin 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
      have h := z.isLt
      rcases z with ⟨n,hn⟩
      rcases n with _ | _ | _ | n
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · omega
    rcases fe r with rfl | rfl | rfl <;> rcases fe s with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨1,rfl,rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨1,rfl,rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inl rfl
  · intro r s
    by_cases hr : r = s
    · exact .inl hr
    · exact .inr (.inl (decide_eq_true hr))
  · intro same
    have q : false = true := same.1 0 2
    exact Bool.noConfusion q

private def parent (speedFirst : Nat) (hp : 0 < speedFirst) :
    Organization Nat Bool where
  occupant b := if b then 1 else 0
  adjacent r s := decide (r ≠ s)
  rate b := if b then speedFirst else 1
  ratePositive b := by cases b <;> simp [hp]

private def child (_ : Bool) : Organization Nat (Fin 3) := oldThree

/-- Same internal child structures are compatible with an altered
    1:1 → 2:1 interface. This falsifies the inference when used without
    the qualification in L7, not L7's explicit statement. -/
theorem lemma7InternalPreservationCounterexample :
    (∀ r, SameForm (child r) (child r)) ∧
    ¬ SameForm (parent 1 (by decide)) (parent 2 (by decide)) := by
  refine ⟨fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_⟩
  intro same
  have q : (1 : Nat) = 2 := same.2 true false
  exact (by decide : (1 : Nat) ≠ 2) q

end BodyAudit
end EthicaPartII
#print axioms EthicaPartII.BodyAudit.lemma4WeakReplacementCounterexample
#print axioms EthicaPartII.BodyAudit.lemma7InternalPreservationCounterexample
