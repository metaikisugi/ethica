namespace EthicaOriginalLocal

inductive III36Circumstance where
  | retained | incidental
  deriving DecidableEq
def iii36OriginalCircumstance (_ : III36Circumstance) : Prop := True
def iii36RecordedCue (c : III36Circumstance) : Prop := c = .retained
def iii36AccidentalJoy (c : III36Circumstance) := iii36RecordedCue c
theorem iii36AllOriginalContextNeedNotBeAPairedCue :
    (∀ c, iii36OriginalCircumstance c) ∧
    (∀ c, iii36RecordedCue c → iii36AccidentalJoy c) ∧
    iii36AccidentalJoy .retained ∧ ¬ iii36AccidentalJoy .incidental :=
  ⟨fun _ => trivial,fun _ h => h,rfl,III36Circumstance.noConfusion⟩

def iii37DemandScore (sadness : Nat) : Nat := sadness
def iii37UsableCapacity (sadness : Nat) : Nat := 4 - sadness
def iii37RealizedEffort (sadness : Nat) : Nat :=
  min (iii37DemandScore sadness) (iii37UsableCapacity sadness)
theorem iii37MoreOppositionNeedNotGiveStrongerAttempt :
    (2 : Nat) < 3 ∧ iii37DemandScore 2 < iii37DemandScore 3 ∧
    iii37RealizedEffort 3 < iii37RealizedEffort 2 := by decide

def iii38CombinedSadness (base additional : Nat) := max base additional
theorem iii38AdditionalSadnessNeedNotIncreaseComparison :
    0 < (1 : Nat) ∧ (1 : Nat) < 2 ∧
    iii38CombinedSadness 3 0 = iii38CombinedSadness 3 1 ∧
    iii38CombinedSadness 3 1 = iii38CombinedSadness 3 2 := by decide

inductive III39Choice where
  | continue | abstain
  deriving DecidableEq
def iii39GreaterLoss (_ : III39Choice) : Prop := True
def iii39AvoidsLossByAbstention : Prop := ¬ iii39GreaterLoss .abstain
theorem iii39FearNeedNotPickAbstentionAsPreventive :
    iii39GreaterLoss .continue ∧ ¬ iii39AvoidsLossByAbstention :=
  ⟨trivial,fun preventive => preventive trivial⟩

inductive III40Person where
  | self | other | observer
  deriving DecidableEq
def iii40FeelsAffect : Prop := True
def iii40ImaginesDirectedAffect : Prop := True
def iii40AttributedCause (p : III40Person) : Prop := p = .observer
theorem iii40III41NoSelfCauseDoesNotEnsureOtherAttribution :
    iii40FeelsAffect ∧ iii40ImaginesDirectedAffect ∧
    ¬ iii40AttributedCause .self ∧ iii40AttributedCause .observer ∧
    ¬ iii40AttributedCause .other :=
  ⟨trivial,trivial,III40Person.noConfusion,rfl,III40Person.noConfusion⟩

inductive III42ExpectedSource where
  | recipientGratitude | publicPraise
  deriving DecidableEq
def iii42Ingratitude : Prop := True
def iii42HopesFor (s : III42ExpectedSource) : Prop := s = .publicPraise
def iii42CauseExcluded (s : III42ExpectedSource) : Prop := s = .recipientGratitude
theorem iii42IngratitudeNeedNotBlockTheIntendedReward :
    iii42Ingratitude ∧ iii42HopesFor .publicPraise ∧
    iii42CauseExcluded .recipientGratitude ∧ ¬ iii42CauseExcluded .publicPraise :=
  ⟨trivial,rfl,rfl,III42ExpectedSource.noConfusion⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iii36AllOriginalContextNeedNotBeAPairedCue
#print axioms EthicaOriginalLocal.iii37MoreOppositionNeedNotGiveStrongerAttempt
#print axioms EthicaOriginalLocal.iii38AdditionalSadnessNeedNotIncreaseComparison
#print axioms EthicaOriginalLocal.iii39FearNeedNotPickAbstentionAsPreventive
#print axioms EthicaOriginalLocal.iii40III41NoSelfCauseDoesNotEnsureOtherAttribution
#print axioms EthicaOriginalLocal.iii42IngratitudeNeedNotBlockTheIntendedReward

namespace EthicaOriginalLocal
theorem iii41JoyNeedNotBeAttributedToThePersonWhoLoves :
    iii40FeelsAffect ∧ iii40ImaginesDirectedAffect ∧
    ¬ iii40AttributedCause .self ∧ iii40AttributedCause .observer ∧
    ¬ iii40AttributedCause .other :=
  iii40III41NoSelfCauseDoesNotEnsureOtherAttribution
end EthicaOriginalLocal
#print axioms EthicaOriginalLocal.iii41JoyNeedNotBeAttributedToThePersonWhoLoves
