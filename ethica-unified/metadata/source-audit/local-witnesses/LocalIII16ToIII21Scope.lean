import Ethica.PartIII.TemporalAffect

namespace EthicaOriginalLocal

inductive III16Carrier where
  | original | analogous
  deriving DecidableEq

def iii16HasSameFeature (_ : III16Carrier) : Prop := True
def iii16Attribution (x : III16Carrier) : Prop := x = .original
def iii16ImageActuallyPresents (_ : III16Carrier) : Prop := True
def iii16SameLearnedCue (x : III16Carrier) : Prop := x = .original

theorem iii16SharedFeatureNeedNotActivateLearnedCue :
    (∀ x, iii16HasSameFeature x ∧ iii16ImageActuallyPresents x) ∧
    iii16SameLearnedCue .original ∧ iii16Attribution .original ∧
    ¬ iii16SameLearnedCue .analogous ∧ ¬ iii16Attribution .analogous :=
  ⟨fun _ => ⟨trivial,trivial⟩,rfl,rfl,III16Carrier.noConfusion,III16Carrier.noConfusion⟩

/-- This is the cooccurrence part only; compare the actual magnitudes
    separately with the source effects, rather than assume them unchanged. -/
theorem iii17SameTargetAndEpisodeSufficeForAmbivalence
    {Target Time : Type} (loves hates : Target → Time → Prop)
    (z : Target) (t : Time) (loveByAssociation : loves z t) (hateDirectly : hates z t) :
    loves z t ∧ hates z t := ⟨loveByAssociation,hateDirectly⟩

theorem iii17SourceEqualityDoesNotTransferActualMagnitude :
    ∃ joyAtSource sadAtSource joyNow sadNow : Nat,
      joyAtSource = sadAtSource ∧ joyNow > 0 ∧ sadNow > 0 ∧ joyNow ≠ sadNow :=
  ⟨2,2,1,2,by decide⟩

/-- Same isolated bodily presentation has the same contribution to
    affect under a fixed readout. This does not identify full affect
    after changing an accompanying expectation or doubt. -/
theorem iii18FixedIsolatedPresentationGivesSameReadout
    {X Y : Type} (isolated : EthicaPartIII.TimeReference → X)
    (readout : X → Y) (p q : EthicaPartIII.TimeReference) (same : isolated p = isolated q) :
    readout (isolated p) = readout (isolated q) :=
  congrArg readout same

inductive III19Aspect where
  | belovedMaintained | belovedLost | hatedLost
  deriving DecidableEq

def iii19LocalContribution (a : III19Aspect) : Int :=
  match a with
  | .belovedMaintained => 2
  | .belovedLost => -2
  | .hatedLost => 2
def iii19Background (a : III19Aspect) : Int :=
  match a with
  | .belovedMaintained => -3
  | .belovedLost => 3
  | .hatedLost => -3
def iii19TotalChange (a : III19Aspect) : Int :=
  iii19LocalContribution a + iii19Background a

theorem iii19ParticularEffortDoesNotFixNetAffect :
    0 < iii19LocalContribution .belovedMaintained ∧
    iii19LocalContribution .belovedLost < 0 ∧
    iii19TotalChange .belovedMaintained < 0 ∧ 0 < iii19TotalChange .belovedLost := by
  decide

theorem iii20BlockingThreatDoesNotFixNetJoy :
    0 < iii19LocalContribution .hatedLost ∧ iii19TotalChange .hatedLost < 0 := by
  decide

def iii21ImaginedResponse (representedForce : Nat) : Nat := 3 - representedForce
theorem iii21SamePositiveDirectionNeedNotPreserveMagnitude :
    (1 : Nat) < 2 ∧ 0 < iii21ImaginedResponse 1 ∧
    0 < iii21ImaginedResponse 2 ∧ iii21ImaginedResponse 2 < iii21ImaginedResponse 1 := by
  decide

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iii16SharedFeatureNeedNotActivateLearnedCue
#print axioms EthicaOriginalLocal.iii17SameTargetAndEpisodeSufficeForAmbivalence
#print axioms EthicaOriginalLocal.iii17SourceEqualityDoesNotTransferActualMagnitude
#print axioms EthicaOriginalLocal.iii18FixedIsolatedPresentationGivesSameReadout
#print axioms EthicaOriginalLocal.iii19ParticularEffortDoesNotFixNetAffect
#print axioms EthicaOriginalLocal.iii20BlockingThreatDoesNotFixNetJoy
#print axioms EthicaOriginalLocal.iii21SamePositiveDirectionNeedNotPreserveMagnitude
