import Ethica.Pure.IntrinsicNecessity
namespace EthicaPure
open EthicaPartI

variable (M : EthicaPartI)

/-- Case/time-local sufficiency: it covers the same chosen base
wherever that base is present, fixed before quantifying over time. -/
def TemporallyCarries (g : M.Thing) (a : M.Attribute) (base : Option M.Thing)
    (x : M.Thing) : Prop :=
  ∀ w, M.isCase w → ∀ t, M.AttributeBaseAtTime g a base w t → M.existsAtTime w t x

/-- The second reductio of I.21 and common step of I.22. Qualification
of the base is explicit. This is duration, not D8 eternity and not
the independent reductio against a limiter. -/
theorem attributeConsequenceEnduresWhereBaseIsAlwaysPresent
    (g : M.Thing) (a : M.Attribute) (base : Option M.Thing) (x : M.Thing)
    (continuouslyPresent : ∀ w, M.isCase w → ∀ t, M.AttributeBaseAtTime g a base w t)
    (carried : TemporallyCarries M g a base x) : M.EndlesslyDurable x :=
  fun w valid t => carried w valid t (continuouslyPresent w valid t)

theorem i21DurationSubproofOnAbsoluteBase
    (g : M.Thing) (a : M.Attribute) (x : M.Thing)
    (attr : ∀ w, M.isCase w → ∀ t, M.attributeHoldsAtTime w t a g)
    (carried : TemporallyCarries M g a none x) : M.EndlesslyDurable x :=
  attributeConsequenceEnduresWhereBaseIsAlwaysPresent M g a none x
    (fun w valid t => ⟨attr w valid t,trivial⟩) carried

theorem i22DurationSubproofOnModifiedBase
    (g : M.Thing) (a : M.Attribute) (m x : M.Thing)
    (attr : ∀ w, M.isCase w → ∀ t, M.attributeHoldsAtTime w t a g)
    (modification : M.EndlesslyDurable m)
    (carried : TemporallyCarries M g a (some m) x) : M.EndlesslyDurable x :=
  attributeConsequenceEnduresWhereBaseIsAlwaysPresent M g a (some m) x
    (fun w valid t => ⟨attr w valid t,modification w valid t⟩) carried

/-- I.23's classification is stronger than termination. Well-founded
local sourcing produces a finite route, but does not compress a
route of arbitrary finite depth into one intermediate modification. -/
inductive FiniteAttributeRoute (a : M.Attribute) : M.Thing → Prop where
  | root {x} : M.followsDirectFromAttribute a x → FiniteAttributeRoute a x
  | step {p x} : FiniteAttributeRoute a p → M.InfiniteModePredecessor a p x →
      FiniteAttributeRoute a x

theorem i23WellFoundedLocalSourcingGivesFiniteRoute
    (a : M.Attribute) (x : M.Thing)
    (wf : WellFounded (M.InfiniteModePredecessor a))
    (locals : ∀ y, M.StableInfiniteEffect y →
      M.followsDirectFromAttribute a y ∨ ∃ p, M.InfiniteModePredecessor a p y)
    (stable : M.StableInfiniteEffect x) : FiniteAttributeRoute M a x := by
  revert stable
  refine wf.induction (C := fun y => M.StableInfiniteEffect y → FiniteAttributeRoute M a y) x ?_
  intro y earlier stable
  rcases locals y stable with root | ⟨p,h⟩
  · exact .root root
  · exact .step (earlier p h h.2.1) h

end EthicaPure
