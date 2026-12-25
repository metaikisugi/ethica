import Ethica.I32I33Proof
import Ethica.JointFiniteModel

namespace EthicaPartI
variable (M : EthicaPartI)

/-- Local generation is not silently identified with an unbounded family.
    This version counts mediated effects in a finite chain as well. -/
inductive FiniteEffectChain : M.Thing → M.Thing → Prop
  | next {x y} : M.followsFromFiniteNature x y → FiniteEffectChain x y
  | more {x y z} : FiniteEffectChain x y → M.followsFromFiniteNature y z → FiniteEffectChain x z

def InfinitelyManyChainEffects (x : M.Thing) : Prop :=
  ∃ f : Nat → M.Thing,
    (∀ i j, f i = f j → i = j) ∧ ∀ i, M.FiniteEffectChain x (f i)

namespace Extended
variable (S : ExtendedModel)

/-- CNR 1113–1118: the same fixed order governs volition, intellect,
    motion, and rest. Explicitly preserve the kinematic categories. -/
theorem I32c2SameOrderForMotionRestAndThought (x : S.val.val.Thing)
    (hx : S.val.val.Exists x)
    (_kinds : S.val.val.isVolition x ∨ S.val.val.actualIntellect x ∨
      S.val.val.isMotion x ∨ S.val.val.isRest x) :
    ∀ w v, S.val.val.isCase w → S.val.val.isCase v → S.val.val.sameDivineOrder w v →
      (S.val.val.existsIn w x ↔ S.val.val.existsIn v x) ∧
      ∀ o, S.val.val.DeterminateIn w x o ↔ S.val.val.DeterminateIn v x o := by
  obtain ⟨_,_,order⟩ := I29 S
  intro w v hw hv same
  have fixed := order x hx w v hw hv same
  exact ⟨fixed.1,fun o => (fixed.2 o).1⟩

/-- CNR 1118–1126: even infinitely many effects of a mode do not
    turn that mode into a free cause. This argument uses I.17c2. -/
theorem I32c2InfiniteEffectsDoNotMakeModeFree (x : S.val.val.Thing)
    (mode : S.val.val.Mode x) (_effects : S.val.val.InfinitelyManyChainEffects x) :
    ¬ S.val.val.FreeCause x := by
  obtain ⟨g,hg,_,only⟩ := I17c2 S
  intro free
  exact ModeCannotBeSubstance S x mode ((only x free).symm ▸ hg.1)

/-- The finite or infinite volition branch can also use I.32 directly. -/
theorem I32c2InfiniteEffectsDoNotMakeVolitionFree (w : S.val.val.Case)
    (x : S.val.val.Thing) (o : S.val.val.Operation)
    (hw : S.val.val.isCase w) (hx : S.val.val.Exists x) (hv : S.val.val.isVolition x)
    (act : S.val.val.DeterminateIn w x o) (_effects : S.val.val.InfinitelyManyChainEffects x) :
    ¬ S.val.val.FreeCause x :=
  (I32 S w x o hw hx hv act).2

/-- Canonical composite register for the corollary. The same-order
    comparison and both readings of the many-effects argument are
    separate conclusions, not a shortened alternate proof. -/
theorem I32c2FullComparison :
    S.val.val.I32c2Statement ∧
      (∀ x, S.val.val.Exists x →
        (S.val.val.isMotion x ∨ S.val.val.isRest x) →
        ∀ w v, S.val.val.isCase w → S.val.val.isCase v → S.val.val.sameDivineOrder w v →
          (S.val.val.existsIn w x ↔ S.val.val.existsIn v x) ∧
          ∀ o, S.val.val.DeterminateIn w x o ↔ S.val.val.DeterminateIn v x o) ∧
      (∀ x, S.val.val.Mode x → S.val.val.InfinitelyManyChainEffects x → ¬ S.val.val.FreeCause x) ∧
      (∀ w x o, S.val.val.isCase w → S.val.val.Exists x → S.val.val.isVolition x →
        S.val.val.DeterminateIn w x o → S.val.val.InfinitelyManyChainEffects x →
        ¬ S.val.val.FreeCause x) :=
  ⟨I32c2 S,fun x hx kind =>
      I32c2SameOrderForMotionRestAndThought S x hx (.inr (.inr kind)),
    I32c2InfiniteEffectsDoNotMakeModeFree S,I32c2InfiniteEffectsDoNotMakeVolitionFree S⟩

end Extended

namespace Audit

private theorem mixedHasChainEffects (x : Nat) (hx : x ≠ 0) :
    finiteAndInfinite.InfinitelyManyChainEffects x := by
  have path : ∀ n : Nat, finiteAndInfinite.FiniteEffectChain x (x + n + 1) := by
    intro n
    induction n with
    | zero => exact .next ⟨hx,rfl⟩
    | succ n ih =>
      exact .more ih ⟨Nat.succ_ne_zero _,rfl⟩
  refine ⟨fun n => x+n+1,?_ ,path⟩
  intro i j e
  change x + i + 1 = x + j + 1 at e
  omega

theorem mixedMotionAndRestWithInfiniteEffectsAreNotFree :
    finiteAndInfinite.isMotion (3 : Nat) ∧
      finiteAndInfinite.isRest (4 : Nat) ∧
      ∀ x : Nat, x ≠ 0 →
        finiteAndInfinite.InfinitelyManyChainEffects x ∧ ¬ finiteAndInfinite.FreeCause x := by
  refine ⟨rfl,rfl,?_⟩
  intro x hx
  have inf := mixedHasChainEffects x hx
  exact ⟨inf,Extended.I32c2InfiniteEffectsDoNotMakeModeFree mixedExtended x
    ⟨(0 : Nat),⟨rfl,rfl⟩,hx,rfl⟩ inf⟩

end Audit
end EthicaPartI

#print axioms EthicaPartI.Audit.mixedMotionAndRestWithInfiniteEffectsAreNotFree

#print axioms EthicaPartI.Extended.I32c2FullComparison
