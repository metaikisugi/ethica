namespace EthicaOriginalLocal

inductive IV13Presentation where | present | remembered | merelyContingent
  deriving DecidableEq
def iv13Recalls (p : IV13Presentation) : Prop := p = .remembered
def iv13Excluded (p : IV13Presentation) : Prop := p ≠ .present
def iv13ImageStrength (p : IV13Presentation) : Nat := if p = .present then 2 else 1

theorem iv13RecalledPastNeedNotDisplaceExclusion :
    iv13Recalls .remembered ∧ iv13Excluded .remembered ∧
    iv13Excluded .merelyContingent ∧
    (∀ p, iv13Excluded p → iv13ImageStrength p < iv13ImageStrength .present) ∧
    iv13ImageStrength .remembered = iv13ImageStrength .merelyContingent := by
  refine ⟨rfl,IV13Presentation.noConfusion,IV13Presentation.noConfusion,?_,rfl⟩
  intro p hp
  cases p with
  | present => exact False.elim (hp rfl)
  | remembered => decide
  | merelyContingent => decide

theorem iv14RestraintNeedsAnOpposingAffectivePath
    (asAffect opposite stronger restrains : Prop)
    (iv7 : restrains → opposite ∧ stronger)
    (oppositionIsAffective : opposite → asAffect) :
    restrains → asAffect ∧ opposite ∧ stronger :=
  fun h => ⟨oppositionIsAffective (iv7 h).1,(iv7 h).1,(iv7 h).2⟩

inductive IV15Desire where | rational | contrary | unrelated
  deriving DecidableEq
def iv15Strength (d : IV15Desire) : Nat := if d = .unrelated then 3 else 1
def iv15Opposite (a b : IV15Desire) : Prop :=
  (a = .rational ∧ b = .contrary) ∨ (a = .contrary ∧ b = .rational)
def iv15Suppresses (a b : IV15Desire) : Prop :=
  iv15Opposite a b ∧ iv15Strength b < iv15Strength a

theorem iv15StrongerDesireNeedNotOpposeRationalDesire :
    iv15Strength .rational < iv15Strength .unrelated ∧
    iv15Opposite .contrary .rational ∧
    ¬ ∃ a, iv15Suppresses a .rational := by
  refine ⟨by decide,Or.inr ⟨rfl,rfl⟩,?_⟩
  rintro ⟨a,h⟩
  rcases h.1 with ⟨_,no⟩ | ⟨rfl,_⟩
  · exact IV15Desire.noConfusion no
  · exact Nat.lt_irrefl _ h.2

inductive IV16Scope where | present | future | contingent
  deriving DecidableEq
def iv16Strength : IV16Scope → Nat
  | .present => 3 | .future => 2 | .contingent => 1
def iv16Opponent (b : Bool) : Nat := if b then 4 else 0
def iv16SuppressedBy (s : IV16Scope) (b : Bool) : Prop := iv16Strength s < iv16Opponent b

theorem iv16WeakerFutureDoesNotEnlargeAvailableSuppressors :
    iv16Strength .future < iv16Strength .present ∧
    iv16SuppressedBy .present true ∧
    (∀ b, iv16SuppressedBy .future b ↔ iv16SuppressedBy .present b) := by
  refine ⟨by decide,by unfold iv16SuppressedBy; decide,?_⟩
  intro b
  cases b <;> unfold iv16SuppressedBy <;> decide

theorem iv17StillWeakerContingentDoesNotEnlargeAvailableSuppressors :
    iv16Strength .contingent < iv16Strength .future ∧
    (∀ b, iv16SuppressedBy .contingent b ↔ iv16SuppressedBy .future b) := by
  refine ⟨by decide,?_⟩
  intro b
  cases b <;> unfold iv16SuppressedBy <;> decide

theorem iv18CommonDesireBaselineAndOppositeDirectionsGiveStrictComparison
    (low middle high : Nat) (fromSadness : low ≤ middle) (fromJoy : middle < high) : low < high :=
  Nat.lt_of_le_of_lt fromSadness fromJoy

def iv19OccursByNatureLaw (additionalCause : Bool) : Prop := additionalCause = true
def iv19DesireForTarget (additionalCause : Bool) : Prop := additionalCause = true
theorem iv19NatureLawDoesNotExcludeAnAdditionalCause :
    (∀ c, iv19OccursByNatureLaw c → iv19DesireForTarget c) ∧
    iv19DesireForTarget true ∧ ¬ iv19DesireForTarget false :=
  ⟨fun _ h => h,rfl,Bool.noConfusion⟩

def iv20Vigor (_ : Bool) : Nat := 2
def iv20Attempt (obstructed : Bool) : Prop := obstructed = false
theorem iv20ObservedNeglectNeedNotShowLowerIntrinsicPower :
    iv20Attempt false ∧ ¬ iv20Attempt true ∧ iv20Vigor true = iv20Vigor false :=
  ⟨rfl,Bool.noConfusion,rfl⟩
end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iv13RecalledPastNeedNotDisplaceExclusion
#print axioms EthicaOriginalLocal.iv14RestraintNeedsAnOpposingAffectivePath
#print axioms EthicaOriginalLocal.iv15StrongerDesireNeedNotOpposeRationalDesire
#print axioms EthicaOriginalLocal.iv16WeakerFutureDoesNotEnlargeAvailableSuppressors
#print axioms EthicaOriginalLocal.iv17StillWeakerContingentDoesNotEnlargeAvailableSuppressors
#print axioms EthicaOriginalLocal.iv18CommonDesireBaselineAndOppositeDirectionsGiveStrictComparison
#print axioms EthicaOriginalLocal.iv19NatureLawDoesNotExcludeAnAdditionalCause
#print axioms EthicaOriginalLocal.iv20ObservedNeglectNeedNotShowLowerIntrinsicPower
