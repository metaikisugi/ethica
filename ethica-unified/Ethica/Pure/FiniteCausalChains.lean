import Ethica.Pure.AttributeConsequences
import Ethica.Pure.ParallelOrder

namespace EthicaPure
open EthicaPartI
variable (M : EthicaPartI)

/-- Exhaustiveness is an explicit premise to be established against
D3/D5, I.24c, I.25c, I.26 and the two infinite-effect exclusions.
It is not registered upstream as an axiom or hidden in finite-state data. -/
inductive CauseProfile (w : M.Case) (n : M.FiniteOperativeState w) : Prop where
  | absolute : M.StableInfiniteEffect n.val.1 → CauseProfile w n
  | infiniteModification : M.StableInfiniteEffect n.val.1 → CauseProfile w n
  | finiteModification : (∃ p, M.FiniteOperativePredecessor w p n) → CauseProfile w n

theorem i28ExcludeTwoInfiniteProductionBranches
    (w : M.Case) (n : M.FiniteOperativeState w) (profile : CauseProfile M w n) :
    ∃ p, M.FiniteOperativePredecessor w p n := by
  have collision : ¬ M.StableInfiniteEffect n.val.1 := by
    intro stable
    obtain ⟨k,limited⟩ := n.property.1.2.2
    exact stable.1 k limited
  cases profile with
  | absolute h => exact False.elim (collision h)
  | infiniteModification h => exact False.elim (collision h)
  | finiteModification h => exact h

/-- The book's iterative step after the local predecessor is proved.
The same case is preserved and no claim of pairwise distinctness
or a geometrically well-founded history is made. -/
theorem i28IterateWitnessedFinitePredecessors
    (w : M.Case) (profile : ∀ n, CauseProfile M w n) (root : M.FiniteOperativeState w) :
    ∃ chain : Nat → M.FiniteOperativeState w,
      chain 0 = root ∧ ∀ n, M.FiniteOperativePredecessor w (chain (n+1)) (chain n) := by
  let p (n : M.FiniteOperativeState w) := Classical.choose
    (i28ExcludeTwoInfiniteProductionBranches M w n (profile n))
  let chain : Nat → M.FiniteOperativeState w := fun n => Nat.rec root (fun _ x => p x) n
  exact ⟨chain,rfl,fun n => Classical.choose_spec
    (i28ExcludeTwoInfiniteProductionBranches M w (chain n) (profile (chain n)))⟩

end EthicaPure

namespace EthicaPure.System
open EthicaPartI
variable (S : System)

/-- II.9 conditional transport of the witnessed I.28 predecessor
sequence. The coverage of each finite thing by an existence-idea
is stated separately, without asserting II.3 for free. -/
theorem ii09TransportFinitePredecessorsToIdeas
    (w : S.I.val.Case) (profile : ∀ n, CauseProfile S.I.val w n)
    (representation : ∀ n : S.I.val.FiniteOperativeState w,
      ∃ i, S.I.val.ideatum i = .existence n.val.1)
    (root : S.I.val.FiniteOperativeState w) :
    ∃ (chain : Nat → S.I.val.FiniteOperativeState w) (ideas : Nat → S.I.val.Idea),
      chain 0 = root ∧
      ∀ n, ideas (n+1) ≠ ideas n ∧ S.canonicalIdeaEdge (ideas (n+1)) (ideas n) := by
  obtain ⟨chain,starts,predecessors⟩ := i28IterateWitnessedFinitePredecessors S.I.val w profile root
  let ideas : Nat → S.I.val.Idea := fun n => Classical.choose (representation (chain n))
  have tagged (n : Nat) :
      S.I.val.ideatum (ideas n) = .existence (chain n).val.1 :=
    Classical.choose_spec (representation (chain n))
  refine ⟨chain,ideas,starts,?_⟩
  intro n
  have p := predecessors n
  constructor
  · intro same
    apply p.1
    exact EthicaTarget.existence.inj ((tagged (n+1)).symm.trans
      ((congrArg S.I.val.ideatum same).trans (tagged n)))
  · exact (S.ii07TaggedCausalOrder (ideas (n+1)) (ideas n) (chain (n+1)).val.1
      (.existence (chain n).val.1) (tagged (n+1)) (tagged n)).mpr p.2.1

/-- Immediate distinctness is weaker than an acyclic or pairwise
distinct sequence: an alternating pair already iterates. -/
theorem adjacentDifferentNeedNotBeInjective :
    ∃ f : Nat → Bool, (∀ n, f (n+1) ≠ f n) ∧ f 0 = f 2 := by
  let f : Nat → Bool := fun n => Nat.rec false (fun _ b => !b) n
  refine ⟨f,?_,rfl⟩
  intro n
  change (!f n) ≠ f n
  cases f n <;> decide

end EthicaPure.System
