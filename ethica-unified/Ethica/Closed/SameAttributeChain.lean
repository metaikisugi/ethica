import Ethica.Closed.SplitAttributeModel

namespace EthicaClosed.Audit
open EthicaPartI

/-- Extend the bodily sector beyond its previously isolated example.
The two traced thought modes 104 and 106 remain outside this sector. -/
def chainBodily (x : Nat) : Prop :=
  x = 4 ∨ (108 ≤ x ∧ x % 4 = 0)

instance (x : Nat) : Decidable (chainBodily x) :=
  inferInstanceAs (Decidable (x = 4 ∨ (108 ≤ x ∧ x % 4 = 0)))

def chainAttribute (x : Nat) : Nat := if chainBodily x then 1 else 2

def chainAssigned (x a : Nat) : Prop := x ≠ 0 ∧ a = chainAttribute x

def chainNext (x : Nat) : Nat :=
  if x = 4 then 108 else if x = 104 then 105 else x + 4

theorem chainNextIncreases (x : Nat) : x < chainNext x := by
  unfold chainNext
  split
  · omega
  · split <;> omega

theorem chainBodilyPreserved {x : Nat} (hx : 3 ≤ x) :
    chainBodily (chainNext x) ↔ chainBodily x := by
  unfold chainNext chainBodily
  split
  · omega
  · split <;> omega

theorem chainAttributePreserved {x : Nat} (hx : 3 ≤ x) :
    chainAttribute (chainNext x) = chainAttribute x := by
  unfold chainAttribute
  by_cases b : chainBodily x
  · rw [if_pos ((chainBodilyPreserved hx).mpr b), if_pos b]
  · rw [if_neg (fun q => b ((chainBodilyPreserved hx).mp q)), if_neg b]

def chainExtraCause (c : Nat) : EthicaTarget Nat Bool → Prop
  | .existence x | .operation x _ => 3 ≤ x ∧ c = chainNext x
  | _ => False

abbrev chainBase : EthicaPartI := { splitBase with
  ofAttribute := chainAssigned
  expressesAttributeDeterminately := chainAssigned
  followsUnderModification := fun (_ : Nat) (p x : Nat) =>
    (p = 1 ∧ x = 2) ∨ (3 ≤ x ∧ p = chainNext x)
  causes := fun c t => splitBase.causes c t ∨ chainExtraCause c t
  dependsForKnowledge := fun t c => splitBase.dependsForKnowledge t c ∨ chainExtraCause c t
  includesInKnowledge := fun t c => splitBase.includesInKnowledge t c ∨ chainExtraCause c t
  determinesThis := fun (c x : Nat) o => splitBase.determinesThis c x o ∨ (3 ≤ x ∧ c = chainNext x)
  externallyFixesExistence := fun (c x : Nat) => splitBase.externallyFixesExistence c x ∨ (3 ≤ x ∧ c = chainNext x)
  externallyFixesOperation := fun (c x : Nat) => splitBase.externallyFixesOperation c x ∨ (3 ≤ x ∧ c = chainNext x) }

/-- The new causal edges retain A4; A3 retains universal operative
availability of the original divine cause, not just bare causation. -/
def chainCore : EthicaPartI.CoreModel := by
  let o := splitCore.property
  refine ⟨chainBase,o.d1,o.d2Cross,o.d3,o.d5,o.a1,o.a2,?_,?_,o.a5,o.a6,o.a7⟩
  · refine ⟨fun _ _ _ _ => trivial,?_⟩
    intro w t none _
    exact none ⟨(0 : Nat),.inl (.inl rfl),rfl⟩
  · intro c t edge
    rcases edge with old | new
    · exact ⟨.inl (o.a4 c t old).1,.inl (o.a4 c t old).2⟩
    · exact ⟨.inr new,.inr new⟩

theorem chainFinite (x : Nat) (h : 3 ≤ x) : chainBase.FiniteDeterminate x :=
  EthicaPartII.Audit.taggedFinite x h

/-- The explanatory case b28 is nonvacuous, and every finite mode
has a finite witness under the same attribute. -/
theorem chainFiniteExplanatoryCases :
    ∀ g w a x o, chainBase.God g → chainBase.isCase w → chainBase.AttributeOf a g →
      chainBase.isAffectionOf x g → chainBase.ofAttribute x a → chainBase.FiniteDeterminate x →
      chainBase.determinesThis g x o → chainBase.causes g (.duration x) →
      chainBase.followsDirectFromAttribute a x ∨
        ∃ p, chainBase.ofAttribute p a ∧ chainBase.followsUnderModification a p x ∧
          (chainBase.StableInfiniteEffect p ∨ chainBase.FiniteDeterminate p) := by
  intro g w a x op hg hw ha aff own finite det cons
  change Nat at x
  have n : 3 ≤ (x : Nat) := finite.2.1
  have lt := chainNextIncreases x
  refine .inr ⟨chainNext x, ⟨by omega, own.2.trans (chainAttributePreserved n).symm⟩,
    .inr ⟨n,rfl⟩, .inr (chainFinite _ (by omega))⟩

theorem chainFiniteModifierDeterminesBoth :
    ∀ a w p x o, chainBase.isCase w → chainBase.FiniteDeterminate p → chainBase.FiniteDeterminate x →
      chainBase.ofAttribute p a → chainBase.followsUnderModification a p x →
      p ≠ x ∧ chainBase.causes p (.existence x) ∧ chainBase.determinesThis p x o ∧
        ∃ op, chainBase.DeterminateIn w p op := by
  intro a w p x o hw pf xf own edge
  change Nat at x p
  have hx : 3 ≤ (x : Nat) := xf.2.1
  rcases edge with small | edge
  · have h : (x : Nat) = 2 := small.2
    omega
  · have pr : (p : Nat) = chainNext x := edge.2
    have lt := chainNextIncreases x
    exact ⟨pr.symm ▸ Nat.ne_of_gt lt,.inr edge,.inr edge,false,trivial⟩

def chainStep (w : chainBase.Case) (s : chainBase.FiniteOperativeState w) :
    chainBase.FiniteOperativeState w :=
  ⟨(chainNext s.val.1,s.val.2),chainFinite _ (Nat.le_trans s.property.1.2.1
     (Nat.le_of_lt (chainNextIncreases s.val.1))),trivial⟩

/-- In this model the I.28 existence and operation edges can both stay
on a strictly increasing sequence within the same attribute. -/
theorem chainI28WithConstantAttribute (w : chainBase.Case)
    (s : chainBase.FiniteOperativeState w) :
    ∃ run : Nat → chainBase.FiniteOperativeState w,
      run 0 = s ∧ ∀ i,
        chainBase.FiniteOperativePredecessor w (run (i+1)) (run i) ∧
        (show Nat from (run i).val.1) < (show Nat from (run (i+1)).val.1) ∧
        chainAttribute (run i).val.1 = chainAttribute s.val.1 := by
  let run : Nat → chainBase.FiniteOperativeState w :=
    Nat.rec s (fun _ prior => chainStep w prior)
  refine ⟨run,rfl,?_⟩
  have invariant : ∀ i, chainAttribute (run i).val.1 = chainAttribute s.val.1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (chainAttributePreserved (run i).property.1.2.1).trans ih
  intro i
  have n : (3 : Nat) ≤ (show Nat from (run i).val.1) := (run i).property.1.2.1
  have lt := chainNextIncreases (run i).val.1
  exact ⟨⟨Nat.ne_of_gt lt,.inr ⟨n,rfl⟩,.inr ⟨n,rfl⟩⟩,lt,invariant i⟩

/-- The previous concrete failure was at body 4. The new operative
predecessor is the distinct bodily 108, not the thought mode 5. -/
theorem chainBodyWitness :
    chainBase.ofAttribute (4 : Nat) (1 : Nat) ∧
    chainBase.ofAttribute (108 : Nat) (1 : Nat) ∧
    chainBase.ofAttribute (104 : Nat) (2 : Nat) ∧
    chainBase.ofAttribute (106 : Nat) (2 : Nat) ∧
    chainBase.followsUnderModification (1 : Nat) (108 : Nat) (4 : Nat) ∧
    chainBase.causes (108 : Nat) (.existence (4 : Nat)) ∧
    chainBase.determinesThis (108 : Nat) (4 : Nat) false ∧
    chainBase.DeterminateIn false (108 : Nat) false := by
  exact ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    .inr ⟨by decide,rfl⟩,.inr ⟨by decide,rfl⟩,.inr ⟨by decide,rfl⟩,trivial⟩

/-- The old idea-mode encoding cannot simply be carried over: its
existence idea of 98 has formal bearer 108, on the bodily chain. -/
theorem oldIdeaEncodingHitsBodilyChain :
    splitEpisode.ideaMode (Sum.inl 98) = (108 : Nat) ∧
    chainBase.ofAttribute (108 : Nat) (1 : Nat) ∧
    ¬ chainBase.ofAttribute (108 : Nat) (2 : Nat) :=
  ⟨rfl,chainBodyWitness.2.1,fun a => (by decide : (2 : Nat) ≠ 1) a.2⟩

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.chainCore
#print axioms EthicaClosed.Audit.chainFiniteExplanatoryCases
#print axioms EthicaClosed.Audit.chainFiniteModifierDeterminesBoth
#print axioms EthicaClosed.Audit.chainI28WithConstantAttribute
#print axioms EthicaClosed.Audit.chainBodyWitness
#print axioms EthicaClosed.Audit.oldIdeaEncodingHitsBodilyChain
