import Ethica.PartII.Vocabulary
import Ethica.I32I33Proof

namespace EthicaPartII
namespace Vocabulary
variable {M : EthicaPartI} (N : Vocabulary M)

/-- CNR 1536–1538. D1 uses I.25c's expression coordinate; it does not
    take all things considered under extension to be modes. -/
def Body (x : M.Thing) : Prop :=
  M.Mode x ∧ ∃ g a, M.God g ∧ M.AttributeOf a g ∧ N.extendsAttribute a ∧
    M.ofAttribute x a ∧ M.expressesAttributeDeterminately x a

/-- CNR 1539–1542. The existence and conception formulations remain
    distinct. The biconditional is checked, not silently assumed
    between two independently chosen signature relations. -/
def EssentialBySetting (part whole : M.Thing) : Prop :=
  ∀ w, N.intrinsicCaseAdmissible w →
    (N.intrinsicExists w part → N.intrinsicExists w whole) ∧
    (¬ N.intrinsicExists w part → ¬ N.intrinsicExists w whole)

def EssentialByDoubleDependence (part whole : M.Thing) : Prop :=
  ∀ w, N.intrinsicCaseAdmissible w →
    (N.intrinsicExists w whole ↔ N.intrinsicExists w part) ∧
    (N.intrinsicConceptAvailable w whole ↔ N.intrinsicConceptAvailable w part)

def D2Text : Prop :=
  ∀ x y, N.EssentialBySetting x y ↔ N.EssentialByDoubleDependence x y

/-- CNR 1543–1549. A concept is an act, not mere receipt from its
    object. No globally applicable negative claim about sensation is added. -/
def IdeaOfMind (i : M.Idea) (m : M.Thing) : Prop :=
  N.mind m ∧ N.thinks m ∧ N.formsConcept m i ∧ N.conceptFollowsThinking m i

def D3GlossText : Prop := ∀ i m, N.IdeaOfMind i m → N.mindActsInConcept m i

/-- CNR 1550–1558. The subscripted 'marks' use the idea type as a
    witness-coordinate. Adequacy does not test agreesWith or ideatum. -/
def AdequateIdea (i : M.Idea) : Prop :=
  ∀ mark, N.genuineIntrinsicIdeaMark mark → N.hasIntrinsicIdeaMark i mark

/-- CNR 1559–1563. Indefinite is no assigned termination date, not
    'present at all times'. The interval condition is in the actual case. -/
def ContinuousExistenceBetween (x : M.Thing) (l r : M.Time) : Prop :=
  N.timeNoLater l r ∧ ∀ t, N.timeNoLater l t → N.timeNoLater t r →
    M.existsAtTime M.actualCase t x
def Duration (x : M.Thing) (l r : M.Time) : Prop :=
  N.ContinuousExistenceBetween x l r ∧ ¬ N.intrinsicNatureFixesDurationEnd x

def D5GlossText : Prop :=
  ∀ x l r, N.Duration x l r → ∀ c, M.causes c (.existence x) →
    ¬ N.causesExistenceAlsoFixesDurationEnd c x

def D6Text : Prop := ∀ x y, M.moreReality x y ↔ N.morePerfection x y

/-- CNR 1565–1569. A finite group is constituted relative to one
    particular operation and one joint causal effect; not a new bearer. -/
def SingularThing (x : M.Thing) : Prop := M.FiniteDeterminate x

def SingularGroup (xs : List M.Thing) (o : M.Operation)
    (effect : EthicaTarget M.Thing M.Operation) : Prop :=
  xs ≠ [] ∧ (∀ x ∈ xs, SingularThing x) ∧ N.jointlyProduces xs o effect

def A1IntrinsicallyContingent (x : M.Thing) : Prop :=
  ∃ yes no, N.intrinsicCaseAdmissible yes ∧ N.intrinsicCaseAdmissible no ∧
    N.intrinsicExists yes x ∧ ¬ N.intrinsicExists no x

def II_A1 : Prop := ∀ h, N.human h → ¬ M.SelfCause h ∧ N.A1IntrinsicallyContingent h
def II_A2 : Prop := ∀ h, N.human h → N.thinks h
def II_A3 : Prop :=
  (∀ a x, N.affectionOfMind a x → ∃ i, N.ideaHeldBy i x ∧ N.affectIdeatum a (M.ideatum i)) ∧
    ∃ i x, N.ideaHeldBy i x ∧ ∀ a, ¬ N.nonIdeaThoughtOf a x
def II_A4 : Prop :=
  ∃ h x a b, N.human h ∧ M.Exists h ∧ a ≠ b ∧
    N.sensedAffection h x a ∧ N.sensedAffection h x b
def II_A5 : Prop := ∀ h x, N.human h → SingularThing x → N.sensesOrPerceives h x →
  N.Body x ∨ N.particularThought x

structure CoreLaws : Prop where
  d2 : N.D2Text
  d3 : N.D3GlossText
  d5 : N.D5GlossText
  d6 : N.D6Text
  a1 : N.II_A1
  a2 : N.II_A2
  a3 : N.II_A3
  a4 : N.II_A4
  a5 : N.II_A5

end Vocabulary

def CoreModel (S : EthicaPartI.ExtendedModel) :=
  { N : Vocabulary S.val.val // N.CoreLaws }

/-- I.33 cannot consistently be combined with the stronger gloss which
    gives an actually existing human an absent case in the same complete
    order. This theorem makes no new assumption about human existence. -/
theorem globalAbsenceConflictsWithI33 (S : EthicaPartI.ExtendedModel)
    (x : S.val.val.Thing) (hx : S.val.val.Exists x) :
    ¬ ∃ w, S.val.val.isCase w ∧ ¬ S.val.val.existsIn w x := by
  rintro ⟨w,hw,no⟩
  obtain ⟨_,_,ord⟩ := EthicaPartI.Extended.I33 S
  exact no (((ord S.val.val.actualCase w S.property.b13ActualCaseAdmissible hw).2 x hx).1.mp hx)

end EthicaPartII

#print axioms EthicaPartII.globalAbsenceConflictsWithI33
