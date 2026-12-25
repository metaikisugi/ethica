import Ethica.PartII.II46ToII49
import Ethica.PartII.ImaginationScholia

namespace EthicaPartIII
universe u

/-- No new object, operation, idea, case, or time carrier is introduced. -/
structure Vocabulary {M : EthicaPartI.{u}} (N : EthicaPartII.Vocabulary M) where
  causallyContributes : M.Thing → M.Thing → Prop
  clearFromCauseAlone : M.Thing → M.Thing → Prop
  effectIn : M.Thing → M.Thing → Prop
  isBodilyModificationOf : M.Thing → M.Thing → Prop
  ideaOfModification : M.Idea → M.Thing → Prop
  capacityAt : M.Thing → M.Time → Nat
  supportsExercise : M.Thing → M.Thing → Prop
  impedesExercise : M.Thing → M.Thing → Prop
  bodilyChangeBetween : M.Thing → M.Time → M.Time → Prop
  preservesTrace : M.Thing → M.Thing → M.Time → M.Time → Prop
  preservesImage : M.Thing → M.Thing → M.Time → M.Time → Prop

namespace Vocabulary

variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} (A : Vocabulary N)

def AdequateCause (c effect : M.Thing) : Prop :=
  A.causallyContributes c effect ∧ A.clearFromCauseAlone c effect

def PartialCause (c effect : M.Thing) : Prop :=
  A.causallyContributes c effect ∧ ¬ A.clearFromCauseAlone c effect

def Acts (h effect : M.Thing) : Prop :=
  M.EffectFollowsFromNature h effect ∧ A.AdequateCause h effect

def Suffers (h effect : M.Thing) : Prop :=
  (A.effectIn effect h ∨ M.EffectFollowsFromNature h effect) ∧ A.PartialCause h effect

def FunctionalVariation (b e : M.Thing) (t v : M.Time) : Prop :=
  A.capacityAt b t < A.capacityAt b v ∨ A.capacityAt b v < A.capacityAt b t ∨
  A.supportsExercise e b ∨ A.impedesExercise e b

def Affect (b e : M.Thing) (i : M.Idea) (t v : M.Time) : Prop :=
  A.isBodilyModificationOf e b ∧ A.FunctionalVariation b e t v ∧ A.ideaOfModification i e

def ActiveAffect (b e : M.Thing) (i : M.Idea) (t v : M.Time) : Prop :=
  A.Affect b e i t v ∧ A.AdequateCause b e

def PassiveAffect (b e : M.Thing) (i : M.Idea) (t v : M.Time) : Prop :=
  A.Affect b e i t v ∧ ¬ A.AdequateCause b e

theorem actionAndPassionCannotBeSameEffectInSameScope (h x : M.Thing) :
    A.Acts h x → ¬ A.Suffers h x :=
  fun act pass => pass.2.2 act.2.2

structure BodilyPostulates : Prop where
  post1VariationAndNeutrality :
    ∀ h b, N.human h → N.directMindObject h b → N.Body b →
      (∃ e t v, A.isBodilyModificationOf e b ∧ A.capacityAt b t < A.capacityAt b v) ∧
      (∃ e t v, A.isBodilyModificationOf e b ∧ A.capacityAt b v < A.capacityAt b t) ∧
      (∃ e t v, A.isBodilyModificationOf e b ∧ A.capacityAt b t = A.capacityAt b v)
  post2ChangeCanPreserveTraceAndImage :
    ∀ h b, N.human h → N.directMindObject h b → N.Body b →
      ∃ obj t v, A.bodilyChangeBetween b t v ∧ A.preservesTrace b obj t v ∧ A.preservesImage b obj t v

end Vocabulary
end EthicaPartIII
