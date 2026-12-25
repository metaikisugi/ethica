import Ethica.PartIV.CounterAffect

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : Vocabulary A}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}

inductive ModalFraming where
  | asNecessary | asUndetermined | asCausallyPossible | asContingent

/-- Same token contribution, with a separate support and exclusion coordinate.
    Neither the time marker nor the existence of the object is the score. -/
structure PresentationStrength (D : AssociatedPower E) where
  extraSupport : M.Thing → M.Thing → M.Time → Nat → Int
  exclusion : M.Thing → M.Thing → M.Time → Nat → Nat
  presenceAsHere : M.Thing → M.Thing → M.Time → Nat → Prop
  framing : M.Thing → M.Thing → M.Time → Nat → ModalFraming → Prop
  awareAbsentNow : M.Thing → M.Thing → M.Time → Prop
  recallCueActive : M.Thing → M.Thing → M.Time → Nat → Prop

namespace PresentationStrength
variable (C : PresentationStrength D)

def score (h x : M.Thing) (t : M.Time) (s : Nat) : Int :=
  (D.signedContribution h x t).natAbs + C.extraSupport h x t s - (C.exclusion h x t s : Int)

theorem IV09 (h x : M.Thing) (t : M.Time) (now other : Nat)
    (supportFixed : C.extraSupport h x t now = C.extraSupport h x t other)
    (lowerExclusion : C.exclusion h x t now < C.exclusion h x t other) :
    C.score h x t other < C.score h x t now := by
  unfold score
  omega

theorem IV09Imaged (h x : M.Thing) (t : M.Time) (now other : Nat)
    (seen : C.presenceAsHere h x t now) (notHere : ¬ C.presenceAsHere h x t other)
    (link : C.presenceAsHere h x t now → ¬ C.presenceAsHere h x t other →
      C.exclusion h x t now < C.exclusion h x t other)
    (fixed : C.extraSupport h x t now = C.extraSupport h x t other) :
    C.score h x t other < C.score h x t now :=
  C.IV09 h x t now other fixed (link seen notHere)

theorem IV09IsolatedSame (h x : M.Thing) (t : M.Time) (s u : Nat)
    (supportFixed : C.extraSupport h x t s = C.extraSupport h x t u)
    (equallyUnblocked : C.exclusion h x t s = C.exclusion h x t u) :
    C.score h x t s = C.score h x t u := by
  simp [score,supportFixed,equallyUnblocked]

theorem IV10 (h x : M.Thing) (t : M.Time) (near far limit d e : Nat)
    (fixed : C.extraSupport h x t near = C.extraSupport h x t far)
    (earlier : d < e) (dWithin : d < limit)
    (nearBias : C.exclusion h x t near = Vocabulary.apparentDistance limit d)
    (farBias : C.exclusion h x t far = Vocabulary.apparentDistance limit e) :
    C.score h x t far < C.score h x t near := by
  apply C.IV09 h x t near far fixed
  rw [nearBias,farBias]
  unfold Vocabulary.apparentDistance
  omega

theorem IV10s (h x : M.Thing) (t : M.Time) (s u limit d e : Nat)
    (fixed : C.extraSupport h x t s = C.extraSupport h x t u)
    (sBias : C.exclusion h x t s = Vocabulary.apparentDistance limit d)
    (uBias : C.exclusion h x t u = Vocabulary.apparentDistance limit e)
    (hd : limit ≤ d) (he : limit ≤ e) :
    C.score h x t s = C.score h x t u :=
  C.IV09IsolatedSame h x t s u fixed (sBias.trans ((Vocabulary.farDatesCanAppearEquallyDistant limit d e hd he).trans uBias.symm))

theorem IV11 (h x : M.Thing) (t : M.Time) (n u : Nat)
    (contextToExclusion :
      C.framing h x t n .asNecessary → C.framing h x t u .asUndetermined →
        C.exclusion h x t n < C.exclusion h x t u)
    (necessary : C.framing h x t n .asNecessary) (other : C.framing h x t u .asUndetermined)
    (fixed : C.extraSupport h x t n = C.extraSupport h x t u) :
    C.score h x t u < C.score h x t n :=
  C.IV09 h x t n u fixed (contextToExclusion necessary other)

theorem IV12 (h x : M.Thing) (t : M.Time) (possible contingent : Nat)
    (absent : C.awareAbsentNow h x t)
    (p : C.framing h x t possible .asCausallyPossible)
    (c : C.framing h x t contingent .asContingent)
    (moreSupport : C.awareAbsentNow h x t → C.framing h x t possible .asCausallyPossible →
      C.framing h x t contingent .asContingent →
        C.extraSupport h x t contingent < C.extraSupport h x t possible)
    (fixedExclusion : C.exclusion h x t possible = C.exclusion h x t contingent) :
    C.score h x t contingent < C.score h x t possible := by
  have stronger := moreSupport absent p c
  unfold score
  omega

theorem IV12c (h x : M.Thing) (t : M.Time) (now possible contingent : Nat)
    (pBeatsC : C.score h x t contingent < C.score h x t possible)
    (fixed : C.extraSupport h x t now = C.extraSupport h x t possible)
    (lowerExclusion : C.exclusion h x t now < C.exclusion h x t possible) :
    C.score h x t contingent < C.score h x t now :=
  Int.lt_trans pBeatsC (C.IV09 h x t now possible fixed lowerExclusion)

theorem IV13 (h x : M.Thing) (t : M.Time) (past contingent : Nat)
    (memory : C.recallCueActive h x t past) (absent : C.awareAbsentNow h x t)
    (c : C.framing h x t contingent .asContingent)
    (recallReducesExclusion : C.recallCueActive h x t past → C.awareAbsentNow h x t →
      C.framing h x t contingent .asContingent → C.exclusion h x t past < C.exclusion h x t contingent)
    (fixed : C.extraSupport h x t past = C.extraSupport h x t contingent) :
    C.score h x t contingent < C.score h x t past :=
  C.IV09 h x t past contingent fixed (recallReducesExclusion memory absent c)
end PresentationStrength

/-- A label without an effect on the cause images cannot reorder a score. -/
theorem mereLabelChangeCanLeaveIntensityUnchanged :
    ∃ label : Bool → ModalFraming, ∃ intensity : Bool → Nat,
      label false = .asNecessary ∧ label true = .asUndetermined ∧ intensity false = intensity true :=
  ⟨fun b => if b then .asUndetermined else .asNecessary,fun _ => 7,rfl,rfl,rfl⟩

end EthicaPartIV
#print axioms EthicaPartIV.PresentationStrength.IV09
#print axioms EthicaPartIV.PresentationStrength.IV10
#print axioms EthicaPartIV.PresentationStrength.IV11
#print axioms EthicaPartIV.PresentationStrength.IV12
#print axioms EthicaPartIV.PresentationStrength.IV13
