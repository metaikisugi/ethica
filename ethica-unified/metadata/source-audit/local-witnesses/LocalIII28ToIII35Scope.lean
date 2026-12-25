namespace EthicaOriginalLocal

inductive III28Target where
  | depictedRealization | bodilyRehearsal | producingExternalObject
  deriving DecidableEq

def iii28ImaginesAsActual (m : III28Target) : Prop := m = .depictedRealization
def iii28CorrespondingBodyAct (i b : III28Target) : Prop :=
  i = .depictedRealization ∧ b = .bodilyRehearsal
def iii28StrivesFor (m : III28Target) : Prop := m = .depictedRealization ∨ m = .bodilyRehearsal
theorem iii28ParallelStrivingNeedNotProduceSameExternalTarget :
    iii28ImaginesAsActual .depictedRealization ∧
    iii28CorrespondingBodyAct .depictedRealization .bodilyRehearsal ∧
    iii28StrivesFor .depictedRealization ∧ iii28StrivesFor .bodilyRehearsal ∧
    ¬ iii28StrivesFor .producingExternalObject :=
  ⟨rfl,⟨rfl,rfl⟩,.inl rfl,.inr rfl,fun a => a.elim III28Target.noConfusion III28Target.noConfusion⟩

theorem iii29IfTransferredMotiveIsForSameAction
    (imaginedApproval imaginedDisapproval loveAct hateAct promote avoid : Prop)
    (approvalImitates : imaginedApproval → loveAct)
    (aversionImitates : imaginedDisapproval → hateAct)
    (promoteRule : loveAct → promote)
    (avoidRule : hateAct → avoid) :
    (imaginedApproval → promote) ∧ (imaginedDisapproval → avoid) :=
  ⟨fun a => promoteRule (approvalImitates a),fun a => avoidRule (aversionImitates a)⟩

inductive III30Token where
  | ourAction | othersJoy | copiedJoy
  deriving DecidableEq
def iii30SelfCause (x : III30Token) : Prop := x = .ourAction
def iii30Observed (_ : III30Token) : Prop := True
def iii30Copies (a b : III30Token) : Prop := a=.othersJoy ∧ b=.copiedJoy
theorem iii30SelfAwarenessOfActionDoesNotCoupleCopiedAffect :
    iii30Observed .ourAction ∧ iii30Observed .othersJoy ∧
    iii30Observed .copiedJoy ∧ iii30Copies .othersJoy .copiedJoy ∧
    iii30SelfCause .ourAction ∧ ¬ iii30SelfCause .copiedJoy :=
  ⟨trivial,trivial,trivial,⟨rfl,rfl⟩,rfl,III30Token.noConfusion⟩

inductive III31Time where
  | early | late
  deriving DecidableEq
def iii31InitialLove (_ : III31Time) : Prop := True
def iii31WithNewCause (t : III31Time) : Prop := t = .early
theorem iii31AdditionalActiveCauseDoesNotGiveConstancy :
    iii31InitialLove .early ∧ iii31InitialLove .late ∧
    iii31WithNewCause .early ∧ ¬ iii31WithNewCause .late :=
  ⟨trivial,trivial,rfl,III31Time.noConfusion⟩

inductive III32Holder where
  | competitor | oneself
  deriving DecidableEq
def iii32Possesses (later : Bool) (owner : III32Holder) : Prop :=
  owner = if later then .oneself else .competitor
theorem iii32ExclusiveOwnershipAllowsTemporalSuccession :
    (∀ t x y, iii32Possesses t x → iii32Possesses t y → x=y) ∧
    iii32Possesses false .competitor ∧ iii32Possesses true .oneself :=
  ⟨fun _ _ _ hx hy => hx.trans hy.symm,rfl,rfl⟩

inductive III33JoySource where
  | recipientOwn | giver
  deriving DecidableEq
def iii33AimsToBringJoy (_ : III33JoySource) : Prop := True
def iii33AimsForAttribution (x : III33JoySource) : Prop := x = .giver
theorem iii33OfferingJoyNeedNotAimAtReciprocalAttribution :
    iii33AimsToBringJoy .recipientOwn ∧
    ¬ iii33AimsForAttribution .recipientOwn ∧
    iii33AimsForAttribution .giver :=
  ⟨trivial,III33JoySource.noConfusion,rfl⟩

def iii34SelfJoy (beneficiaryJoy : Nat) : Nat := 3-beneficiaryJoy
theorem iii34SelfAttributionDoesNotForceForcePreservation :
    (1 : Nat)<2 ∧ 0 < iii34SelfJoy 1 ∧ 0 < iii34SelfJoy 2 ∧
    iii34SelfJoy 2 < iii34SelfJoy 1 := by
  decide

inductive III35Person where
  | beloved | rival
  deriving DecidableEq
def iii35PresentImage (_ : III35Person) : Prop := True
def iii35JudgedCause (x : III35Person) : Prop := x = .beloved
theorem iii35RivalImageNeedNotBecomeAnAttributedCause :
    iii35PresentImage .beloved ∧ iii35PresentImage .rival ∧
    iii35JudgedCause .beloved ∧ ¬ iii35JudgedCause .rival :=
  ⟨trivial,trivial,rfl,III35Person.noConfusion⟩

end EthicaOriginalLocal
#print axioms EthicaOriginalLocal.iii28ParallelStrivingNeedNotProduceSameExternalTarget
#print axioms EthicaOriginalLocal.iii29IfTransferredMotiveIsForSameAction
#print axioms EthicaOriginalLocal.iii30SelfAwarenessOfActionDoesNotCoupleCopiedAffect
#print axioms EthicaOriginalLocal.iii31AdditionalActiveCauseDoesNotGiveConstancy
#print axioms EthicaOriginalLocal.iii32ExclusiveOwnershipAllowsTemporalSuccession
#print axioms EthicaOriginalLocal.iii33OfferingJoyNeedNotAimAtReciprocalAttribution
#print axioms EthicaOriginalLocal.iii34SelfAttributionDoesNotForceForcePreservation
#print axioms EthicaOriginalLocal.iii35RivalImageNeedNotBecomeAnAttributedCause
