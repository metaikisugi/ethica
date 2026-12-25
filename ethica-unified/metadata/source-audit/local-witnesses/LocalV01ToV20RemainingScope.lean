namespace EthicaOriginalLocal

theorem v01CorrespondingOrderInBothDirections
    {A B : Type} (idea : A → B) (bodilyPrecedes : A → A → Prop)
    (idealPrecedes : B → B → Prop)
    (ii7 : ∀ a b, idealPrecedes (idea a) (idea b) ↔ bodilyPrecedes a b)
    (a b : A) : idealPrecedes (idea a) (idea b) ↔ bodilyPrecedes a b :=
  ii7 a b

def v10ContraryPassion (_ : Bool) : Prop := False
def v10CanOrganizeIdeas (otherInput : Bool) : Prop := otherInput = true
theorem v10AbsenceOfThisObstacleDoesNotProduceOrderingAbility :
    (∀ b, ¬ v10ContraryPassion b) ∧
    v10CanOrganizeIdeas true ∧ ¬ v10CanOrganizeIdeas false :=
  ⟨fun _ h => h,rfl,Bool.noConfusion⟩

def v12FrequentAttention (clear : Bool) : Nat := if clear then 3 else 1
def v12JointExposure (clear : Bool) : Nat := if clear then 0 else 1
theorem v12MoreFrequentSeparatePresentationsNeedNotMakeJointPresentationsMoreFrequent :
    v12FrequentAttention false < v12FrequentAttention true ∧
    v12JointExposure true < v12JointExposure false :=
  ⟨by decide,by decide⟩

def v14DistinctRepresentation (_ : Bool) : Prop := True
def v14OntologicalDependence (_ : Bool) : Prop := True
def v14ActuallyAssociatesWithGod (state : Bool) : Prop := state = true
theorem v14OntologyAndDistinctnessDoNotSupplyAnAssociativeAct :
    v14DistinctRepresentation false ∧ v14OntologicalDependence false ∧
    ¬ v14ActuallyAssociatesWithGod false ∧ v14ActuallyAssociatesWithGod true :=
  ⟨trivial,trivial,Bool.noConfusion,rfl⟩

def v14CanAdvance (a b : Bool) : Prop := a = b

theorem v14AvailableIdeaNeedNotGiveAnAvailableRelatingOperation :
    (∀ a, v14DistinctRepresentation a ∧ v14OntologicalDependence a) ∧
    (∃ b, v14ActuallyAssociatesWithGod b) ∧
    ¬ (∃ b, v14CanAdvance false b ∧ v14ActuallyAssociatesWithGod b) := by
  refine ⟨fun _ => ⟨trivial,trivial⟩,⟨true,rfl⟩,?_⟩
  rintro ⟨b,ab,assoc⟩
  exact Bool.noConfusion (ab.trans assoc)

def v15UnderstandsMore (higher : Bool) : Nat := if higher then 2 else 1
def v15JoyAndDivineCause (_ : Bool) : Prop := True
def v15Strength (_ : Bool) : Nat := 1
theorem v15LoveCanHoldAtBothLevelsWithoutAStrengthIncrease :
    v15UnderstandsMore false < v15UnderstandsMore true ∧ (∀ b, v15JoyAndDivineCause b) ∧
    v15Strength false = v15Strength true :=
  ⟨by decide,fun _ => trivial,rfl⟩

def v16Links (divineLove : Bool) : Nat := if divineLove then 3 else 1
def v16Occupied (divineLove : Bool) : Nat := if divineLove then 1 else 2
theorem v16MoreAssociationsDoesNotEntailOccupyingTheMindMost :
    v16Links false < v16Links true ∧ v16Occupied true < v16Occupied false :=
  ⟨by decide,by decide⟩

theorem v17NoJoyOrSadnessFromAnInvariantPerfection
    (increases decreases joy sadness : Prop)
    (immovable : ¬ increases ∧ ¬ decreases)
    (affects : (joy → increases) ∧ (sadness → decreases)) : ¬ joy ∧ ¬ sadness :=
  ⟨fun h => immovable.1 (affects.1 h),fun h => immovable.2 (affects.2 h)⟩

def v17True (_ : Bool) : Prop := True
def v17Adequate (full : Bool) : Prop := full = true
def v17Passion (full : Bool) : Prop := ¬ v17Adequate full
theorem v17TruthOfAllDoesNotByItselfExcludeAnInadequateBearer :
    (∀ b, v17True b) ∧ (∀ b, v17Passion b ↔ ¬ v17Adequate b) ∧
    v17Adequate true ∧ v17Passion false :=
  ⟨fun _ => trivial,fun _ => Iff.rfl,rfl,Bool.noConfusion⟩

inductive V18Mode where | adequate | confused
  deriving DecidableEq
def v18GodNamed (_ : V18Mode) : Prop := True
def v18Sadness (m : V18Mode) : Prop := m = .confused
theorem v18ExclusionWithinAdequateUnderstandingDoesNotExcludeASeparateConfusedIdea :
    (∀ m, v18GodNamed m) ∧ ¬ v18Sadness .adequate ∧ v18Sadness .confused :=
  ⟨fun _ => trivial,V18Mode.noConfusion,rfl⟩

theorem v19ImpossibleRequitalAndItsIntentAreDistinct
    (isGod divineRequital seeksRequital : Prop)
    (immovable : isGod → ¬ divineRequital)
    (actual : isGod) (seeks : seeksRequital) :
    seeksRequital ∧ ¬ divineRequital := ⟨seeks,immovable actual⟩

def v20Sharing (_ : Bool) : Prop := True
def v20EmotionalStrength (number : Nat) : Nat := if number = 0 then 1 else 2
def v20ManyCoLovers (more : Bool) : Nat := if more then 2 else 1
theorem v20CommunalityDoesNotForceStrictIncreaseWithEachCoLover :
    (∀ b, v20Sharing b) ∧ v20ManyCoLovers false < v20ManyCoLovers true ∧
    v20EmotionalStrength 0 < v20EmotionalStrength 1 ∧
    v20EmotionalStrength (v20ManyCoLovers false) = v20EmotionalStrength (v20ManyCoLovers true) :=
  ⟨fun _ => trivial,by decide,by decide,rfl⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v01CorrespondingOrderInBothDirections
#print axioms EthicaOriginalLocal.v10AbsenceOfThisObstacleDoesNotProduceOrderingAbility
#print axioms EthicaOriginalLocal.v12MoreFrequentSeparatePresentationsNeedNotMakeJointPresentationsMoreFrequent
#print axioms EthicaOriginalLocal.v14OntologyAndDistinctnessDoNotSupplyAnAssociativeAct
#print axioms EthicaOriginalLocal.v15LoveCanHoldAtBothLevelsWithoutAStrengthIncrease
#print axioms EthicaOriginalLocal.v16MoreAssociationsDoesNotEntailOccupyingTheMindMost
#print axioms EthicaOriginalLocal.v17NoJoyOrSadnessFromAnInvariantPerfection
#print axioms EthicaOriginalLocal.v18ExclusionWithinAdequateUnderstandingDoesNotExcludeASeparateConfusedIdea
#print axioms EthicaOriginalLocal.v19ImpossibleRequitalAndItsIntentAreDistinct
#print axioms EthicaOriginalLocal.v20CommunalityDoesNotForceStrictIncreaseWithEachCoLover

#print axioms EthicaOriginalLocal.v14AvailableIdeaNeedNotGiveAnAvailableRelatingOperation
#print axioms EthicaOriginalLocal.v17TruthOfAllDoesNotByItselfExcludeAnInadequateBearer
