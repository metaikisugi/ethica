namespace EthicaOriginalLocal

inductive III50Cue where | learned | unrelated | uncertain
  deriving DecidableEq
def iii50ExcitesJoy (x : III50Cue) : Prop := x = .learned ∨ x = .uncertain
def iii50InvolvesUncertainOutcome (x : III50Cue) : Prop := x = .uncertain
def iii50Hope (x : III50Cue) : Prop := iii50ExcitesJoy x ∧ iii50InvolvesUncertainOutcome x
theorem iii50OccasionalJoyNeedNotIncludeUncertainOutcome :
    iii50ExcitesJoy .learned ∧ iii50Hope .uncertain ∧ ¬ iii50Hope .learned ∧ ¬ iii50Hope .unrelated :=
  ⟨.inl rfl,⟨.inr rfl,rfl⟩,fun h => III50Cue.noConfusion h.2,fun h => III50Cue.noConfusion h.2⟩

def iii51AffectOfObject (bodyState : Bool) (o : Bool) : Bool :=
  if o then true else bodyState
theorem iii51VariedReceptionDoesNotForceVariedReceptionOfThisObject :
    iii51AffectOfObject false false ≠ iii51AffectOfObject true false ∧
    (∀ s t, iii51AffectOfObject s true = iii51AffectOfObject t true) := by
  exact ⟨Bool.noConfusion,fun _ _ => rfl⟩

theorem iii51FixedObjectCanDistinguishDifferentReceptiveConfigurations
    {State Object Effect : Type} (response : State → Object → Effect)
    (s t : State) (x : Object)
    (different : s ≠ t)
    (axiomOnThisRange : ∀ a b, a ≠ b → response a x ≠ response b x) :
    response s x ≠ response t x := axiomOnThisRange s t different

def iii52InitialObject (_ : Bool) (_ : Nat) : Prop := True
def iii52RecallsAnother (associated : Bool) (moment : Nat) : Prop :=
  associated = true ∧ 0 < moment
theorem iii52RecallingAnotherNeedNotShortenObjectAttention :
    iii52RecallsAnother true 1 ∧ (∀ t, ¬ iii52RecallsAnother false t) ∧
    (∀ t, iii52InitialObject true t ↔ iii52InitialObject false t) :=
  ⟨⟨rfl,by decide⟩,fun _ h => Bool.noConfusion h.1,fun _ => Iff.rfl⟩

inductive III53State where | prior | clearer
  deriving DecidableEq
def iii53ContemplatesOwnPower (s : III53State) : Prop := s = .clearer
def iii53Power (_ : III53State) : Nat := 2
def iii53Joy : Prop := iii53Power .prior < iii53Power .clearer
theorem iii53SelfContemplationNeedNotIncreaseActualPower :
    iii53ContemplatesOwnPower .clearer ∧ ¬ iii53ContemplatesOwnPower .prior ∧ ¬ iii53Joy :=
  ⟨rfl,III53State.noConfusion,by unfold iii53Joy iii53Power; decide⟩

inductive III54Image where | realizedPower | anticipatedObstacle
  deriving DecidableEq
def iii54AffirmsCapacity (x : III54Image) : Prop := x = .realizedPower
def iii54EffortSustainsLife (_ : III54Image) : Prop := True
def iii54EffortToImagine (_ : III54Image) : Prop := True
theorem iii54EffortCanDepictAnObstacleAsAMeans :
    iii54AffirmsCapacity .realizedPower ∧ iii54EffortSustainsLife .anticipatedObstacle ∧
    iii54EffortToImagine .anticipatedObstacle ∧ ¬ iii54AffirmsCapacity .anticipatedObstacle :=
  ⟨rfl,trivial,trivial,III54Image.noConfusion⟩

inductive III55Capacity where | currentAim | unrelatedSkill
  deriving DecidableEq
def iii55ImaginedInability (x : III55Capacity) : Prop := x = .unrelatedSkill
def iii55ActivelySeeks (x : III55Capacity) : Prop := x = .currentAim
def iii55Blocked (x : III55Capacity) : Prop := iii55ImaginedInability x ∧ iii55ActivelySeeks x
theorem iii55InabilityNeedNotBeAboutAnEffortNowObstructed :
    iii55ImaginedInability .unrelatedSkill ∧ iii55ActivelySeeks .currentAim ∧
    ¬ ∃ x, iii55Blocked x := by
  exact ⟨rfl,rfl,fun ⟨_,a,b⟩ => III55Capacity.noConfusion (a.symm.trans b)⟩

inductive III56Content where | first | second
  deriving DecidableEq
structure III56Response where
  records : III56Content
  direction : Bool
def iii56Produces (o : III56Content) : III56Response := ⟨o,true⟩
def iii56AffectType (r : III56Response) : Bool := r.direction
theorem iii56DistinctIncludedNaturesNeedNotGiveDistinctAffectTypes :
    (∀ o, (iii56Produces o).records = o) ∧
    III56Content.first ≠ III56Content.second ∧
    iii56AffectType (iii56Produces .first) = iii56AffectType (iii56Produces .second) :=
  ⟨fun _ => rfl,III56Content.noConfusion,rfl⟩

def iii56WithBodyState (o : III56Content) (bodyState : Bool) : III56Response :=
  ⟨o,bodyState⟩
theorem iii56OneObjectCanLeaveDifferentCombinedTypes :
    (iii56WithBodyState .first false).records = (iii56WithBodyState .first true).records ∧
    iii56AffectType (iii56WithBodyState .first false) ≠
      iii56AffectType (iii56WithBodyState .first true) := ⟨rfl,Bool.noConfusion⟩

def iii57Essence (p : Bool) : Nat := if p then 2 else 1
def iii57RecordedPower (p : Bool) : Nat := min (iii57Essence p) 1
theorem iii57DifferentEssenceNeedNotGiveDifferentResponseDegree :
    iii57Essence false ≠ iii57Essence true ∧
    iii57RecordedPower false = iii57RecordedPower true := by
  decide

inductive III58Episode where | understanding | pleasure
  deriving DecidableEq
def iii58Adequate (e : III58Episode) : Prop := e = .understanding
def iii58Acts := iii58Adequate
def iii58SelfJoy (e : III58Episode) : Prop := e = .pleasure
theorem iii58AdequateActionAndSelfJoyNeedNotHaveTheSameOrigin :
    iii58Acts .understanding ∧ iii58SelfJoy .pleasure ∧
    ¬ ∃ e, iii58Acts e ∧ iii58SelfJoy e :=
  ⟨rfl,rfl,fun ⟨_,a,b⟩ => III58Episode.noConfusion (a.symm.trans b)⟩

theorem iii58GivenAdequateStrivingGivesActiveDesire {X : Type}
    (adequate active striving : X → Prop) (x : X) (hx : adequate x)
    (iii1 : ∀ y, adequate y → active y) (iii9 : ∀ y, adequate y → striving y) :
    active x ∧ striving x := ⟨iii1 x hx,iii9 x hx⟩

inductive III59Cause where | ownNature | otherAgent
  deriving DecidableEq
def iii59CauseOfChange (c : III59Cause) : Prop := c = .ownNature
def iii59CompleteOwnCause : Prop := iii59CauseOfChange .ownNature ∧ ¬ iii59CauseOfChange .otherAgent
def iii59Sadness : Prop := (1 : Nat) < 2
theorem iii59DecreasingPowerDoesNotAloneExcludeAnAdequateCause :
    iii59CompleteOwnCause ∧ iii59Sadness := by
  exact ⟨⟨rfl,III59Cause.noConfusion⟩,by unfold iii59Sadness; decide⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iii50OccasionalJoyNeedNotIncludeUncertainOutcome
#print axioms EthicaOriginalLocal.iii51VariedReceptionDoesNotForceVariedReceptionOfThisObject
#print axioms EthicaOriginalLocal.iii52RecallingAnotherNeedNotShortenObjectAttention
#print axioms EthicaOriginalLocal.iii53SelfContemplationNeedNotIncreaseActualPower
#print axioms EthicaOriginalLocal.iii54EffortCanDepictAnObstacleAsAMeans
#print axioms EthicaOriginalLocal.iii55InabilityNeedNotBeAboutAnEffortNowObstructed
#print axioms EthicaOriginalLocal.iii56DistinctIncludedNaturesNeedNotGiveDistinctAffectTypes
#print axioms EthicaOriginalLocal.iii57DifferentEssenceNeedNotGiveDifferentResponseDegree
#print axioms EthicaOriginalLocal.iii58AdequateActionAndSelfJoyNeedNotHaveTheSameOrigin
#print axioms EthicaOriginalLocal.iii59DecreasingPowerDoesNotAloneExcludeAnAdequateCause

#print axioms EthicaOriginalLocal.iii51FixedObjectCanDistinguishDifferentReceptiveConfigurations
#print axioms EthicaOriginalLocal.iii56OneObjectCanLeaveDifferentCombinedTypes
#print axioms EthicaOriginalLocal.iii58GivenAdequateStrivingGivesActiveDesire
