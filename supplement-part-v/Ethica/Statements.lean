import Ethica.Core
namespace EthicaPartI
variable (M : EthicaPartI)

def PriorInNature (s x : M.Thing) : Prop :=
  M.through x s ∧ ¬ M.through s x

def I01Statement : Prop :=
  ∀ s x, M.Substance s → M.isAffectionOf x s → M.PriorInNature s x

def DisjointAttributes (x y : M.Thing) : Prop :=
  ¬ ∃ a, M.AttributeOf a x ∧ M.AttributeOf a y

def I02Statement : Prop :=
  ∀ x y, M.Substance x → M.Substance y → M.DisjointAttributes x y → ¬ M.sharesFeature x y

def I03Statement : Prop :=
  ∀ x y, x ≠ y → ¬ M.sharesFeature x y → ¬ M.causes x (.existence y)

def I06cStatement : Prop :=
  ∀ x y, M.Substance x → y ≠ x → ¬ M.produces y x

def I07Statement : Prop :=
  ∀ x, M.Substance x → M.essenceInvolvesExistence x

/-- Proper cardinal comparison; not the order of an arbitrary finite
    count when the bearer has infinitely many attributes. -/
def AttrInjection (x y : M.Thing) : Prop :=
  ∃ f : {a : M.Attribute // M.AttributeOf a x} →
    {a : M.Attribute // M.AttributeOf a y},
    ∀ a b, f a = f b → a = b

def I09Statement : Prop :=
  ∀ x y, M.moreReality x y → M.AttrInjection y x ∧ ¬ M.AttrInjection x y

def I16Statement : Prop :=
  ∀ g, M.God g →
    (∀ x, M.inIntellectScope x → M.followsFromNature g x) ∧
    ∃ f : Nat → M.Thing, (∀ m n, f m = f n → m = n) ∧
      ∀ n, M.inIntellectScope (f n) ∧ M.followsFromNature g (f n)

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

/-- I.6 excludes production by a distinct substance, not by a mode. -/
def I06Statement : Prop :=
  ∀ x y, M.Substance x → M.Substance y → y ≠ x → ¬ M.produces y x

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def SubstanceOrMode (x : M.Thing) : Prop := M.Substance x ∨ M.Mode x

def SubstantialBearer (x s : M.Thing) : Prop :=
  M.Substance s ∧ (x = s ∨ M.isAffectionOf x s)

/-- Attributes belong to substances. A mode is compared by the attributes
    of its substantial bearer, not by assigning attributes to it directly. -/
def AttributeProfile (x : M.Thing) (a : M.Attribute) : Prop :=
  ∃ s, M.SubstantialBearer x s ∧ M.AttributeOf a s

inductive AffectionRole
  | owns | isThisMode

def AffectionProfile (x : M.Thing) (role : AffectionRole) (m s : M.Thing) : Prop :=
  M.Substance s ∧ M.isAffectionOf m s ∧
    match role with
    | .owns => x = s
    | .isThisMode => x = m

def AttributeContrast (x y : M.Thing) : Prop :=
  ∃ a, (M.AttributeProfile x a ∧ ¬ M.AttributeProfile y a) ∨
       (M.AttributeProfile y a ∧ ¬ M.AttributeProfile x a)

def AffectionContrast (x y : M.Thing) : Prop :=
  ∃ r m s, (M.AffectionProfile x r m s ∧ ¬ M.AffectionProfile y r m s) ∨
           (M.AffectionProfile y r m s ∧ ¬ M.AffectionProfile x r m s)

def I04Statement : Prop :=
  ∀ x y, M.Exists x → M.Exists y → x ≠ y →
    M.AttributeContrast x y ∨ M.AffectionContrast x y

def I05Statement : Prop :=
  ∀ x y a, M.Exists x → M.Exists y → M.Substance x → M.Substance y →
    M.AttributeOf a x → M.AttributeOf a y → x = y

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

/-- Unlimited in its kind is not having infinitely many attributes.
    These kinship and limitation relations do not carry a history index. -/
def UnlimitedInKind (x : M.Thing) : Prop := ∀ k, ¬ M.FiniteInKind k x

def I08Statement : Prop :=
  ∀ x, M.Substance x → M.Exists x ∧ M.UnlimitedInKind x

def AttributeSelfConceived (a : M.Attribute) : Prop :=
  ¬ ∃ b, b ≠ a ∧ M.attributeNeeds a b

def I10Statement : Prop :=
  ∀ x a, M.Substance x → M.AttributeOf a x → M.AttributeSelfConceived a

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def ExistsNecessarily (x : M.Thing) : Prop :=
  ∀ w, M.isCase w → M.existsIn w x

def I11Statement : Prop := ∃ g, M.God g ∧ M.ExistsNecessarily g

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def PartOf (p s : M.Thing) : Prop := p = s ∨ M.properPartOf p s

def Overlap (p q : M.Thing) : Prop := ∃ r, M.PartOf r p ∧ M.PartOf r q

/-- A two-component split: proper disjoint components jointly cover
    the proper parts under the overlap reading of coverage. -/
def TwoPartDivision (s p q : M.Thing) : Prop :=
  p ≠ s ∧ q ≠ s ∧ p ≠ q ∧ M.properPartOf p s ∧ M.properPartOf q s ∧
    ¬ M.Overlap p q ∧
    ∀ r, M.properPartOf r s → M.Overlap r p ∨ M.Overlap r q

def ExistsWithout (s p : M.Thing) : Prop :=
  ∃ w, M.isCase w ∧ M.existsIn w s ∧ ¬ M.existsIn w p

def AttributeDivisibleInTrueConception (a : M.Attribute) (s : M.Thing) : Prop :=
  M.divisionConceivedThrough a s ∧
    ∃ i, M.isTrueIdea i ∧ M.ideatum i = .essence s

def I12Statement : Prop :=
  ∀ s a, M.Substance s → M.AttributeOf a s → ¬ M.AttributeDivisibleInTrueConception a s

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def Indivisible (s : M.Thing) : Prop := ¬ ∃ p q, M.TwoPartDivision s p q

def I13Statement : Prop := ∀ g, M.God g → M.Indivisible g

def I13cStatement : Prop := ∀ s, M.Substance s → M.Indivisible s

def I14Statement : Prop :=
  ∃ g, M.God g ∧ M.Exists g ∧
    (∀ s, M.Exists s → M.Substance s → s = g) ∧
    (∀ s, M.conceivedAsSubstance s → s = g)

def I14c1Statement : Prop :=
  ∃ g, M.Exists g ∧ M.God g ∧
    ∀ s, M.Exists s → M.Substance s → s = g

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def I14c2Statement : Prop :=
  ∃ g, M.God g ∧ ∀ x, M.Exists x → M.physicalBody x ∨ M.thought x →
    ∃ a, M.AttributeOf a g ∧
      (M.representsAttribute x a ∨ (M.isAffectionOf x g ∧ M.ofAttribute x a))

def InGod (g x : M.Thing) : Prop :=
  (x = g ∧ M.inItself x) ∨ M.inThing x g

def ConceivedThroughGod (g x : M.Thing) : Prop :=
  (x = g ∧ M.conceivedThroughSelf x) ∨ M.through x g

def I15Statement : Prop :=
  ∃ g, M.God g ∧ M.ExistsNecessarily g ∧
    (∀ x, M.Exists x → M.InGod g x ∧ M.ConceivedThroughGod g x) ∧
    (∀ x, M.SubstanceOrMode x → M.ConceivedThroughGod g x)

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def I16c1Statement : Prop :=
  ∀ g, M.God g → ∀ x, M.inIntellectScope x → M.causes g (.existence x)

/-- Non-accidental on this reading means that the effect follows
    from the cause's nature, not merely from another circumstance. -/
def AccidentallyCauses (g x : M.Thing) : Prop :=
  M.causes g (.existence x) ∧ ¬ M.followsFromNature g x

def I16c2Statement : Prop :=
  ∀ g, M.God g → ∀ x, M.inIntellectScope x →
    M.causes g (.existence x) ∧ M.followsFromNature g x ∧ ¬ M.AccidentallyCauses g x

def I16c3Statement : Prop :=
  ∀ g, M.God g →
    (∀ x, M.inIntellectScope x → M.causes g (.existence x)) ∧
    (∀ c, c ≠ g → ¬ M.causes c (.existence g))

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

/-- The comparative sentence at CNR 646–649. A strict ordering of
    definitional consequence sets here is not inferred from I.9’s
    ordering of attribute sets. -/
def DefinitionalPropertyInjection (x y : M.Thing) : Prop :=
  ∃ f : {u : M.Thing // M.definitionalConsequence x u} →
    {u : M.Thing // M.definitionalConsequence y u},
    ∀ a b, f a = f b → a = b

def I16ComparativeSentence : Prop :=
  ∀ x y, M.moreReality x y →
    M.DefinitionalPropertyInjection y x ∧ ¬ M.DefinitionalPropertyInjection x y

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def I17Statement : Prop :=
  ∀ g, M.God g → M.selfAloneDeterminesAction g ∧
    ∀ c, c ≠ g → ¬ M.externallyFixesOperation c g

def I17c1Statement : Prop :=
  ∀ g, M.God g → ∀ c, M.incitesAction c g → M.isNaturePerfectionOf c g

def FreeCause (x : M.Thing) : Prop :=
  M.Free x ∧ ∃ t, M.causes x t

def I17c2Statement : Prop :=
  ∃ g, M.God g ∧ M.FreeCause g ∧ ∀ x, M.FreeCause x → x = g

def I18Statement : Prop :=
  ∃ g, M.God g ∧
    (∀ x, M.Exists x →
      (x = g ∧ M.SelfCause x) ∨ (M.causes g (.existence x) ∧ M.InGod g x)) ∧
    (∀ x, M.Exists x → M.causes g (.existence x) → M.InGod g x) ∧
    (∀ x, M.Exists x → M.Substance x → x = g)

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def AttributeEternal (a : M.Attribute) (g : M.Thing) : Prop :=
  ∀ k, M.admissibleDefinitionReading k → M.attributeDefinitionHolds k a g →
    M.attributeExistsInReading k a g

def I19Statement : Prop :=
  ∀ g, M.God g → M.Eternal g ∧ ∀ a, M.AttributeOf a g → M.AttributeEternal a g

def I20Statement : Prop :=
  ∀ g, M.God g → M.essenceAspect g = M.existenceAspect g

def AspectEternallyTrue (g : M.Thing) (p : M.Aspect) : Prop :=
  ∀ k, M.admissibleDefinitionReading k → M.ownDefinitionHolds k g →
    M.aspectTrueInReading k g p

def I20c1Statement : Prop :=
  ∀ g, M.God g →
    M.AspectEternallyTrue g (M.existenceAspect g) ∧ M.AspectEternallyTrue g (M.essenceAspect g)

def I20c2Statement : Prop :=
  ∀ g, M.God g → ∀ w v, M.isCase w → M.isCase v →
    (M.existsIn w g ↔ M.existsIn v g) ∧
    ∀ a, M.AttributeOf a g →
      (M.attributeExpressedInCase w a g ↔ M.attributeExpressedInCase v a g)

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def StableInfiniteEffect (x : M.Thing) : Prop :=
  M.UnlimitedInKind x ∧ M.EndlesslyDurable x ∧ M.ExistsNecessarily x

/-- none is the absolute attribute; some m takes it under m.
    Both cases use precisely the same time and definition-case carriers. -/
def AttributeBaseInView (g : M.Thing) (a : M.Attribute) (base : Option M.Thing)
    (v : M.DefinitionCase) : Prop :=
  M.attributeHeldInView v a g ∧
    match base with
    | none => True
    | some m => M.modificationHeldInView v a m

def AttributeBaseAtTime (g : M.Thing) (a : M.Attribute) (base : Option M.Thing)
    (w : M.Case) (t : M.Time) : Prop :=
  M.attributeHoldsAtTime w t a g ∧
    match base with
    | none => True
    | some m => M.existsAtTime w t m

def RawAttributeConsequence (a : M.Attribute) (base : Option M.Thing) (x : M.Thing) : Prop :=
  match base with
  | none => M.followsDirectFromAttribute a x
  | some m => M.ofAttribute m a ∧ M.followsUnderModification a m x

def I21Statement : Prop :=
  ∀ g a x, M.God g → M.AttributeOf a g → M.followsDirectFromAttribute a x →
    M.StableInfiniteEffect x

def I22Statement : Prop :=
  ∀ g a m x, M.God g → M.AttributeOf a g → M.ofAttribute m a →
    M.StableInfiniteEffect m → M.followsUnderModification a m x →
    M.StableInfiniteEffect x

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

/-- Read from effect x toward its genuine same-attribute explanatory
    predecessor p. Accessibility concerns this relation only. -/
def InfiniteModePredecessor (a : M.Attribute) (p x : M.Thing) : Prop :=
  M.ofAttribute p a ∧ M.StableInfiniteEffect p ∧ M.followsUnderModification a p x

def AbsoluteRootRoute (a : M.Attribute) (x : M.Thing) : Prop :=
  M.followsDirectFromAttribute a x ∨
    ∃ r, M.ofAttribute r a ∧ M.StableInfiniteEffect r ∧ M.followsDirectFromAttribute a r ∧
      M.followsUnderModification a r x

def I23Statement : Prop :=
  ∃ g, M.God g ∧ ∀ x, M.Mode x → M.StableInfiniteEffect x →
    ∃ a, M.AttributeOf a g ∧ M.ofAttribute x a ∧ M.AbsoluteRootRoute a x

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def I24Statement : Prop :=
  ∀ g x, M.God g → x ≠ g → M.produces g x → ¬ M.essenceInvolvesExistence x

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def I24cStatement : Prop :=
  ∀ g x, M.God g → x ≠ g → M.Exists x → M.produces g x →
    M.causes g (.existence x) ∧ ¬ M.essenceInvolvesDuration x ∧
      M.ultimateConserves g x ∧ M.causes g (.duration x)

def I25Statement : Prop :=
  ∃ g, M.God g ∧ ∀ x, M.Exists x → x ≠ g →
    M.causes g (.existence x) ∧ M.causes g (.essence x)

def I25cStatement : Prop :=
  ∃ g, M.God g ∧ ∀ x, M.Exists x → x ≠ g →
    M.isAffectionOf x g ∧
      ∃ a, M.AttributeOf a g ∧ M.ofAttribute x a ∧ M.expressesAttributeDeterminately x a

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def I26Statement : Prop :=
  ∃ g, M.God g ∧
    (∀ w x o, M.isCase w → M.DeterminateIn w x o → M.determinesThis g x o) ∧
    (∀ w x o, M.isCase w → ¬ M.determinesThis g x o →
      ¬ (M.determinesThis x x o ∧ M.DeterminateIn w x o))

def SuccessfullyUndoes (w : M.Case) (x : M.Thing) (o : M.Operation) : Prop :=
  M.attemptsToUndoDetermination w x o ∧ ¬ M.DeterminateIn w x o

def I27Statement : Prop :=
  ∀ g w x o, M.God g → M.isCase w → M.determinesThis g x o →
    ¬ M.SuccessfullyUndoes w x o

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def FiniteDeterminate (x : M.Thing) : Prop :=
  M.Exists x ∧ M.hasDeterminateExistence x ∧ ∃ k, M.FiniteInKind k x

def FiniteOperativeState (w : M.Case) := { n : M.Thing × M.Operation //
  M.FiniteDeterminate n.1 ∧ M.DeterminateIn w n.1 n.2 }

def FiniteOperativePredecessor (w : M.Case)
    (p n : M.FiniteOperativeState w) : Prop :=
  p.val.1 ≠ n.val.1 ∧ M.causes p.val.1 (.existence n.val.1) ∧
    M.determinesThis p.val.1 n.val.1 n.val.2

def I28Statement : Prop :=
  ∀ w, M.isCase w → ∀ n : M.FiniteOperativeState w,
    ∃ chain : Nat → M.FiniteOperativeState w,
      chain 0 = n ∧ ∀ i, M.FiniteOperativePredecessor w (chain (i+1)) (chain i)

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def I29Statement : Prop :=
  ∃ g, M.God g ∧ ∀ x, M.Exists x → ∀ w v, M.isCase w → M.isCase v →
    M.sameDivineOrder w v →
    (M.existsIn w x ↔ M.existsIn v x) ∧
    ∀ o, (M.DeterminateIn w x o ↔ M.DeterminateIn v x o) ∧
      (M.determinesThis g x o → ¬ M.SuccessfullyUndoes w x o)

def NaturaNaturans (g : M.Thing) : Prop := M.God g ∧ M.FreeCause g

def NaturaNaturansAttribute (g : M.Thing) (a : M.Attribute) : Prop :=
  M.NaturaNaturans g ∧ M.AttributeOf a g ∧ M.expressesInfEternalEssence a g

def NaturaNaturata (g x : M.Thing) : Prop :=
  M.Mode x ∧ M.InGod g x ∧ M.ConceivedThroughGod g x ∧ M.followsFromNature g x

def TargetBearer : EthicaTarget M.Thing M.Operation → M.Thing
  | .existence x | .essence x | .duration x | .operation x _ => x

def I30Statement : Prop :=
  ∃ g, M.God g ∧ ∀ x i, M.actualIntellect x → M.ideaInIntellect i x →
    ∃ a, M.AttributeOf a g ∧ M.ideaUnderAttribute i a ∧
      (M.TargetBearer (M.ideatum i) = g ∨
        (M.isAffectionOf (M.TargetBearer (M.ideatum i)) g ∧ M.ofAttribute (M.TargetBearer (M.ideatum i)) a))

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def ActOfThought (x : M.Thing) : Prop :=
  M.actualIntellect x ∨ M.isVolition x ∨ M.isDesire x ∨ M.isLove x

def I31Statement : Prop :=
  ∃ g, M.NaturaNaturans g ∧ ∀ x, M.Exists x → M.ActOfThought x →
    M.NaturaNaturata g x ∧ ¬ M.NaturaNaturans x ∧
      ∃ a, M.AttributeOf a g ∧ M.thoughtAttribute a ∧ M.ofAttribute x a

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def I32Statement : Prop :=
  ∀ w x o, M.isCase w → M.Exists x → M.isVolition x → M.DeterminateIn w x o →
    (∃ c, c ≠ x ∧ M.causes c (.existence x) ∧ M.determinesThis c x o) ∧ ¬ M.FreeCause x

def I32c1Statement : Prop :=
  ∀ g w x o, M.God g → M.isCase w → M.Exists x → M.isVolition x →
    M.DeterminateIn w x o → M.incitesAction x g → ¬ M.FreeCause x

def I32c2Statement : Prop :=
  ∀ x w v, M.Exists x → (M.isVolition x ∨ M.actualIntellect x ∨ M.physicalBody x) →
    M.isCase w → M.isCase v → M.sameDivineOrder w v →
    (M.existsIn w x ↔ M.existsIn v x) ∧ ∀ o, M.DeterminateIn w x o ↔ M.DeterminateIn v x o

def I33Statement : Prop :=
  ∃ g, M.God g ∧ ∀ w v, M.isCase w → M.isCase v →
    M.sameDivineOrder w v ∧ ∀ x, M.Exists x →
      (M.existsIn w x ↔ M.existsIn v x) ∧
      ∀ o, M.DeterminateIn w x o ↔ M.DeterminateIn v x o

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

def I34Statement : Prop :=
  ∀ g, M.God g → M.powerAspect g = M.essenceAspect g

def I35Statement : Prop :=
  ∀ g x, M.God g → M.conceivedInPowerOf x g → M.ExistsNecessarily x

def EffectFollowsFromNature (x y : M.Thing) : Prop :=
  M.followsFromNature x y ∨ M.followsFromFiniteNature x y

def I36Statement : Prop := ∀ x, M.Exists x → ∃ y, M.EffectFollowsFromNature x y

end EthicaPartI

namespace EthicaPartI
variable (M : EthicaPartI)

/-- I.8s2: fix a nature by a kind and a representative, and count its
    actual individuals, not the objects in a definition. -/
def CensusMember (k : M.Kind) (anchor x : M.Thing) : Prop :=
  M.Exists x ∧ (x = anchor ∨ M.sameNatureInKind k x anchor)

def ExactCensus (k : M.Kind) (anchor : M.Thing) (n : Nat) : Prop :=
  ∃ f : Fin n → {x // M.CensusMember k anchor x},
    (∀ i j, f i = f j → i = j) ∧ ∀ x, ∃ i, f i = x

/-- None denotes absence of a finite cardinal, without an arbitrary
    choice of cardinal arithmetic for the infinite case. -/
def CensusSize (k : M.Kind) (anchor : M.Thing) : Option Nat → Prop
  | some n => M.ExactCensus k anchor n
  | none => ¬ ∃ n, M.ExactCensus k anchor n

def PluralCensus (k : M.Kind) (anchor : M.Thing) : Prop :=
  ∃ x y, M.CensusMember k anchor x ∧ M.CensusMember k anchor y ∧ x ≠ y

def ActualCensusReason (c : M.Thing) (k : M.Kind) (anchor : M.Thing)
    (size : Option Nat) : Prop :=
  M.CensusSize k anchor size ∧ M.explainsKindMultiplicity c k anchor size

end EthicaPartI
