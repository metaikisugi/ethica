namespace EthicaOriginalLocal

inductive III12Means where
  | sustainingImage | quietExercise
  deriving DecidableEq

def iii12BodyPower (later : Bool) : Nat := if later then 2 else 1
def iii12MindPower := iii12BodyPower
def iii12PresentImage (later : Bool) : Prop := later = true
def iii12BodilyInvolvement := iii12PresentImage
def iii12Seeks (m : III12Means) : Prop := m = .quietExercise
def iii12SupportsPersistence (_ : III12Means) : Prop := True

/-- The same image/body token genuinely increases both powers, but
    specifying an increase and an effort of persistence does not yet
    specify that the agent strives for *this representation*. -/
theorem iii12SupportedImageNeedNotBeSoughtAsMeans :
    (∀ t, iii12PresentImage t ↔ iii12BodilyInvolvement t) ∧
    iii12PresentImage true ∧
    iii12BodyPower false < iii12BodyPower true ∧ iii12MindPower false < iii12MindPower true ∧
    (∃ m, iii12Seeks m ∧ iii12SupportsPersistence m) ∧
    iii12SupportsPersistence .sustainingImage ∧ ¬ iii12Seeks .sustainingImage :=
  ⟨fun _ => Iff.rfl,rfl,by decide,by decide,⟨.quietExercise,rfl,trivial⟩,trivial,
    III12Means.noConfusion⟩

inductive III13Means where
  | recallIncompatible | changeActivity
  deriving DecidableEq

def iii13Blocks (m : III13Means) : Prop := m = .recallIncompatible
def iii13AimsAt (m : III13Means) : Prop := m = .changeActivity
def iii13DamagingImage (b : Bool) : Prop := b = false
def iii13RemovesImpediment (m : III13Means) : Prop := m = .changeActivity

/-- There really is an incompatible image, but restoration can be
    sought by a different route. No successful recall is assumed. -/
theorem iii13ConatusNeedNotSelectRecall :
    iii13DamagingImage false ∧
    iii13Blocks .recallIncompatible ∧
    (∃ m, iii13AimsAt m ∧ iii13RemovesImpediment m) ∧
    ¬ (∃ m, iii13AimsAt m ∧ iii13Blocks m) := by
  refine ⟨rfl,rfl,⟨.changeActivity,rfl,rfl⟩,?_⟩
  rintro ⟨m,a,b⟩
  exact (by decide : III13Means.changeActivity ≠ .recallIncompatible) (a.symm.trans b)

inductive III14Time where
  | earlier | later
  deriving DecidableEq
inductive III14Item where
  | cue | partner
  deriving DecidableEq

def iii14KnownObject (_ : III14Time) (_ : III14Item) : Prop := True
def iii14HasAffect (t : III14Time) (i : III14Item) : Prop := t = .earlier ∨ i = .cue

theorem iii14ActualRecallNeedNotReplayCoupledAffect :
    iii14HasAffect .earlier .cue ∧ iii14HasAffect .earlier .partner ∧
    iii14HasAffect .later .cue ∧ iii14KnownObject .later .partner ∧
    ¬ iii14HasAffect .later .partner := by
  exact ⟨.inl rfl,.inl rfl,.inr rfl,trivial,fun h =>
    h.elim III14Time.noConfusion III14Item.noConfusion⟩

inductive III15Object where
  | learnedNeutral | unpaired
  deriving DecidableEq
inductive III15Affect where
  | joy | sadness | desire
  deriving DecidableEq

def iii15Pairable (e : III15Object) (a : III15Affect) : Prop :=
  e = .learnedNeutral ∧ (a = .joy ∨ a = .sadness)
def iii15ByAccident := iii15Pairable

theorem iii15TransferAtAnActualPairDoesNotGiveAllPairs :
    (∀ e a, iii15Pairable e a → iii15ByAccident e a) ∧
    iii15ByAccident .learnedNeutral .joy ∧
    iii15ByAccident .learnedNeutral .sadness ∧
    ¬ iii15ByAccident .learnedNeutral .desire ∧
    ¬ iii15ByAccident .unpaired .joy := by
  exact ⟨fun _ _ h => h,⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,
    fun h => h.2.elim III15Affect.noConfusion III15Affect.noConfusion,
    fun h => III15Object.noConfusion h.1⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iii12SupportedImageNeedNotBeSoughtAsMeans
#print axioms EthicaOriginalLocal.iii13ConatusNeedNotSelectRecall
#print axioms EthicaOriginalLocal.iii14ActualRecallNeedNotReplayCoupledAffect
#print axioms EthicaOriginalLocal.iii15TransferAtAnActualPairDoesNotGiveAllPairs
