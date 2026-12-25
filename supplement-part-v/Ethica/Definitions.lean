import Ethica.Vocabulary

namespace EthicaPartI
variable (M : EthicaPartI)

/-- CNR 69–71: the first formulation of self-cause. -/
def SelfCause (x : M.Thing) : Prop := M.essenceInvolvesExistence x

/-- CNR 69–71: the explicit 'sive' correspondence. -/
def D1Text : Prop := ∀ x, M.SelfCause x ↔ ¬ M.conceivableNonexistence x

/-- CNR 72–73: y is OTHER and of the same nature in k. -/
def FiniteInKind (k : M.Kind) (x : M.Thing) : Prop :=
  ∃ y, y ≠ x ∧ M.sameNatureInKind k y x ∧ M.canLimit k y x

/-- CNR 74–75: illustration, not an additional universal metaphysical axiom. -/
def D2BodyExample (k : M.Kind) (x y : M.Thing) : Prop :=
  M.physicalBody x ∧ M.physicalBody y ∧ y ≠ x ∧
    M.sameNatureInKind k y x ∧ M.canLimit k y x

/-- CNR 75: illustration, not a measure on thought. -/
def D2ThoughtExample (k : M.Kind) (x y : M.Thing) : Prop :=
  M.thought x ∧ M.thought y ∧ y ≠ x ∧
    M.sameNatureInKind k y x ∧ M.canLimit k y x

/-- CNR 76–77: the two excluded directions in the example. -/
def D2CrossKindText : Prop :=
  ∀ k b t, M.physicalBody b → M.thought t →
    ¬ M.canLimit k b t ∧ ¬ M.canLimit k t b

/-- CNR 78–80. The 'hoc est' clause is separate from the object predicate. -/
def Substance (x : M.Thing) : Prop := M.inItself x ∧ M.conceivedThroughSelf x
def D3Text : Prop :=
  ∀ x, M.conceivedThroughSelf x ↔ ¬ ∃ y, y ≠ x ∧ M.through x y

/-- CNR 81–82. The primitive is the intellect's constitutive reading;
    no numerical measure of the essence is inferred from this alias. -/
def AttributeOf (a : M.Attribute) (x : M.Thing) : Prop := M.isAttributeOf a x

/-- CNR 83–84: affection and the 'sive' relational characterization. -/
def Mode (x : M.Thing) : Prop := ∃ s, M.Substance s ∧ M.isAffectionOf x s
def D5Text : Prop :=
  ∀ x, M.Mode x ↔ ∃ y, y ≠ x ∧ M.inThing x y ∧ M.through x y

/-- CNR 85–87: a witnessed infinite family of distinct attributes. -/
def InfiniteAttributeFamily (x : M.Thing) : Prop :=
  ∃ f : Nat → M.Attribute,
    (∀ m n, f m = f n → m = n) ∧ ∀ n, M.AttributeOf (f n) x

/-- CNR 90–95: the absolute clause is not implied by infinite number. -/
def AbsoluteCoverage (x : M.Thing) : Prop :=
  ∀ a, M.expressesEssenceWithoutNegation a → M.AttributeOf a x

def God (x : M.Thing) : Prop :=
  M.Substance x ∧ M.InfiniteAttributeFamily x ∧ M.AbsoluteCoverage x ∧
    ∀ a, M.AttributeOf a x → M.expressesInfEternalEssence a x

/-- CNR 96–100. Intrinsic necessity is compatible with freedom.
    A distinct source of both determinations witnesses constraint. -/
def Free (x : M.Thing) : Prop :=
  M.ownNatureSufficesForExistence x ∧ M.selfAloneDeterminesAction x
def Constrained (x : M.Thing) : Prop :=
  ∃ y, y ≠ x ∧ M.externallyFixesExistence y x ∧ M.externallyFixesOperation y x

/-- CNR 101–103. Definitional consequence ranges over definition-readings. -/
def Eternal (x : M.Thing) : Prop :=
  ∀ k, M.admissibleDefinitionReading k → M.ownDefinitionHolds k x →
    M.existsInDefinitionReading k x

/-- CNR 106–108. This is the distinct temporal claim, not the definition
    of eternity. The explanatory text does not assert the negation of
    eternal duration for an eternal thing. -/
def EndlesslyDurable (x : M.Thing) : Prop :=
  ∀ w, M.isCase w → ∀ t, M.existsAtTime w t x

inductive EternityExplanation where
  | ownDefinition | timeOrDuration

/-- Source D8 explanation: a temporal account is a different kind
    from a definitional explanation, even when there is no endpoint. -/
def ExplainsEternity (k : EternityExplanation) (x : M.Thing) : Prop :=
  match k with
  | .ownDefinition => M.Eternal x
  | .timeOrDuration => False

theorem D8NoTemporalExplanation (x : M.Thing) :
    ¬ M.ExplainsEternity .timeOrDuration x := fun h => h

def D8DefinitionRealized (x : M.Thing) : Prop :=
  ∃ k, M.admissibleDefinitionReading k ∧ M.ownDefinitionHolds k x

end EthicaPartI
