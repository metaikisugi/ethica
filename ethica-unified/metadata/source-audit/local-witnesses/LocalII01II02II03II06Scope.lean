namespace EthicaOriginalLocal

inductive II01Attribute where
  | first | second
  | other (index : Nat)
  deriving DecidableEq

def ii01Expresses (mode : Bool) (a : II01Attribute) : Prop :=
  a = if mode then .second else .first

theorem ii01EachThoughtModeNeedNotGiveOneSharedAttribute :
    (∀ x : Bool, ∃ a, ii01Expresses x a ∧ ∀ b, ii01Expresses x b → b = a) ∧
    ¬ (∃ a, ∀ x : Bool, ii01Expresses x a) := by
  refine ⟨?_,?_⟩
  · intro x
    exact ⟨if x then .second else .first,rfl,fun _ e => e⟩
  · rintro ⟨a,f⟩
    have x : a = .first := f false
    have y : a = .second := f true
    exact II01Attribute.noConfusion (x.symm.trans y)

def ii02ThoughtShares (_ : Bool) (a : II01Attribute) : Prop := a = .first
def ii02ExtensionExpresses := ii01Expresses

theorem ii02UnifiedThoughtDoesNotUnifyExtendedModes :
    (∃ a, ∀ m : Bool, ii02ThoughtShares m a) ∧
    (∀ m : Bool, ∃ a, ii02ExtensionExpresses m a ∧ ∀ b, ii02ExtensionExpresses m b → b = a) ∧
    ¬ (∃ a, ∀ m : Bool, ii02ExtensionExpresses m a) :=
  ⟨⟨.first,fun _ => rfl⟩,ii01EachThoughtModeNeedNotGiveOneSharedAttribute⟩

/-- The first coordinate names the content, the second its manner.
    Distinguish an infinite family of actual content/manner pairs
    from one token representing all contents at once. -/
def ii03Represents (idea : Nat × Nat) (object : Nat) : Prop := idea.1 = object
def ii03Actual (_ : Nat × Nat) : Prop := True

theorem ii03UnlimitedThoughtNeedNotBeOneComprehensiveIdea :
    (∀ object manner, ∃ i : Nat × Nat, ii03Actual i ∧ ii03Represents i object ∧ i.2 = manner) ∧
    ¬ ∃ i : Nat × Nat, ii03Actual i ∧ ∀ object, ii03Represents i object := by
  refine ⟨fun x m => ⟨(x,m),trivial,rfl,rfl⟩,?_⟩
  rintro ⟨i,_,all⟩
  exact (by decide : (0 : Nat) ≠ 1) ((all 0).symm.trans (all 1))

def ii06AttributeConception (a b : II01Attribute) : Prop := a=b
def ii06ModeOwn (_ : Unit) (a : II01Attribute) : Prop := a = .first
def ii06ModeConception (_ : Unit) (a : II01Attribute) : Prop := a = .first ∨ a = .second
def ii06CausalQualification (_ : Unit) (a : II01Attribute) : Prop := a = .first ∨ a = .second

theorem ii06IndependentAttributesNeedNotExcludeCrossQualification :
    (∀ a b, a ≠ b → ¬ ii06AttributeConception a b) ∧
    ii06ModeOwn () .first ∧ ¬ ii06ModeOwn () .second ∧
    ii06ModeConception () .first ∧ ii06ModeConception () .second ∧
    (∀ a, ii06CausalQualification () a → ii06ModeConception () a) ∧
    ii06CausalQualification () .first ∧ ii06CausalQualification () .second :=
  ⟨fun _ _ no eq => no eq,rfl,II01Attribute.noConfusion,.inl rfl,.inr rfl,
    fun _ h => h,.inl rfl,.inr rfl⟩

end EthicaOriginalLocal
#print axioms EthicaOriginalLocal.ii01EachThoughtModeNeedNotGiveOneSharedAttribute
#print axioms EthicaOriginalLocal.ii02UnifiedThoughtDoesNotUnifyExtendedModes
#print axioms EthicaOriginalLocal.ii03UnlimitedThoughtNeedNotBeOneComprehensiveIdea
#print axioms EthicaOriginalLocal.ii06IndependentAttributesNeedNotExcludeCrossQualification
