namespace EthicaOriginalLocal

theorem v34PassionOnlyDuringBodyAtTheSameImaginativeAspect
    (passive image bodyDurable : Prop)
    (definition : passive → image) (v21 : image → bodyDurable) : passive → bodyDurable :=
  fun p => v21 (definition p)

structure V35StablePerfection where
  before : Nat
  after : Nat
  unlimitedKind : Bool

def v35HasTransition (x : V35StablePerfection) : Prop := x.before < x.after
theorem v35FullPerfectionIsNotATransition
    (x : V35StablePerfection) (stable : x.before = x.after) (infinite : x.unlimitedKind = true) :
    x.unlimitedKind = true ∧ ¬ v35HasTransition x := by
  refine ⟨infinite, ?_⟩
  unfold v35HasTransition
  rw [stable]
  exact Nat.lt_irrefl _

inductive V36Exercise where | human | divine
  deriving DecidableEq
def v36CommonOrigin (_ : V36Exercise) : Nat := 1
def v36Token (p : V36Exercise) : Bool := if p = .human then true else false
theorem v36CommonOriginNeedNotIdentifyTheActTokens :
    v36CommonOrigin .human = v36CommonOrigin .divine ∧
    v36Token .human ≠ v36Token .divine :=
  ⟨rfl,by decide⟩

theorem v37AnEternalTruthCannotBeNegatedAtTheIdenticalScope
    (trueNow underSameAspect removable : Prop)
    (eternalTruth : trueNow) (scope : underSameAspect)
    (removalWouldNegate : underSameAspect → removable → ¬ trueNow) :
    ¬ removable :=
  fun h => removalWouldNegate scope h eternalTruth

def v38EternalAspect (increased : Bool) : Nat := if increased then 2 else 1
def v38TemporalFear (_ : Bool) : Nat := 2
theorem v38LargerUnharmedAspectDoesNotReduceFearInAnotherAspect :
    v38EternalAspect false < v38EternalAspect true ∧
    v38TemporalFear false = v38TemporalFear true :=
  ⟨by decide,rfl⟩

def v39Prominent (asEternal : Bool) : Nat := if asEternal then 2 else 1
def v39PartMeasure (asEternal : Bool) : Nat := if asEternal then 1 else 4
theorem v39AttentionProminenceNeedNotBeAMajorityOfParts :
    v39Prominent false < v39Prominent true ∧
    v39PartMeasure true < v39PartMeasure false :=
  ⟨by decide,by decide⟩

theorem v40StrictForwardMapOnACommonTotalOrderGivesReverse
    {X : Type} (perfection activity : X → Nat)
    (forward : ∀ a b, perfection a < perfection b → activity a < activity b)
    (same : ∀ a b, perfection a = perfection b → activity a = activity b)
    (a b : X) : activity a < activity b → perfection a < perfection b := by
  intro greater
  rcases Nat.lt_trichotomy (perfection a) (perfection b) with h | h | h
  · exact h
  · exact False.elim ((Nat.ne_of_lt greater) (same a b h))
  · exact False.elim (Nat.lt_asymm greater (forward b a h))

theorem v41ThePartIVRouteDoesNotUseTheEternalHypothesis
    (rational practical eternal : Prop) (partIV : rational → practical) :
    (rational → practical) ∧ (rational ∧ ¬ eternal → practical) :=
  ⟨partIV,fun h => partIV h.1⟩

def v42Understands (_ : Bool) : Prop := True
def v42IsAbleToRestrain (_ : Bool) : Prop := True
def v42PerformedRestraint (earlier : Bool) : Prop := earlier = true
def v42Bliss (_ : Bool) : Prop := True
theorem v42SharedGroundDoesNotTurnARestraintOutcomeIntoItsCause :
    (∀ b, v42Understands b ∧ v42Bliss b ∧ v42IsAbleToRestrain b) ∧
    (∃ b, v42PerformedRestraint b) ∧
    (∃ b, ¬ v42PerformedRestraint b ∧ v42Bliss b) :=
  ⟨fun _ => ⟨trivial,trivial,trivial⟩,⟨true,rfl⟩,⟨false,Bool.noConfusion,trivial⟩⟩
def v42ThirdUnderstanding (_ : Bool) : Nat := 1
def v42LoveDegree (b : Bool) : Nat := if b then 2 else 1

theorem v42QualitativeOriginDoesNotMakeDegreeInvertible :
    (∀ b, 0 < v42ThirdUnderstanding b → 0 < v42LoveDegree b) ∧
    v42LoveDegree false < v42LoveDegree true ∧
    v42ThirdUnderstanding false = v42ThirdUnderstanding true := by
  refine ⟨?_,by decide,rfl⟩
  intro b _
  cases b <;> decide

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v34PassionOnlyDuringBodyAtTheSameImaginativeAspect
#print axioms EthicaOriginalLocal.v35FullPerfectionIsNotATransition
#print axioms EthicaOriginalLocal.v36CommonOriginNeedNotIdentifyTheActTokens
#print axioms EthicaOriginalLocal.v37AnEternalTruthCannotBeNegatedAtTheIdenticalScope
#print axioms EthicaOriginalLocal.v38LargerUnharmedAspectDoesNotReduceFearInAnotherAspect
#print axioms EthicaOriginalLocal.v39AttentionProminenceNeedNotBeAMajorityOfParts
#print axioms EthicaOriginalLocal.v40StrictForwardMapOnACommonTotalOrderGivesReverse
#print axioms EthicaOriginalLocal.v41ThePartIVRouteDoesNotUseTheEternalHypothesis
#print axioms EthicaOriginalLocal.v42SharedGroundDoesNotTurnARestraintOutcomeIntoItsCause

#print axioms EthicaOriginalLocal.v42QualitativeOriginDoesNotMakeDegreeInvertible
