import Ethica.PartII.Vocabulary
import Ethica.Statements

namespace EthicaPure.PartII
open EthicaPartII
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
  ∀ x y, EssentialBySetting N x y ↔ EssentialByDoubleDependence N x y

/-- CNR 1543–1549. A concept is an act, not mere receipt from its
    object. No globally applicable negative claim about sensation is added. -/
def IdeaOfMind (i : M.Idea) (m : M.Thing) : Prop :=
  N.mind m ∧ N.thinks m ∧ N.formsConcept m i ∧ N.conceptFollowsThinking m i

def D3GlossText : Prop := ∀ i m, IdeaOfMind N i m → N.mindActsInConcept m i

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
  ContinuousExistenceBetween N x l r ∧ ¬ N.intrinsicNatureFixesDurationEnd x

def D5GlossText : Prop :=
  ∀ x l r, Duration N x l r → ∀ c, M.causes c (.existence x) →
    ¬ N.causesExistenceAlsoFixesDurationEnd c x

def D6Text : Prop := ∀ x y, M.moreReality x y ↔ N.morePerfection x y

/-- CNR 1565–1569. A finite group is constituted relative to one
    particular operation and one joint causal effect; not a new bearer. -/
def SingularThing (_ : Vocabulary M) (x : M.Thing) : Prop := M.FiniteDeterminate x

def SingularGroup (xs : List M.Thing) (o : M.Operation)
    (effect : EthicaTarget M.Thing M.Operation) : Prop :=
  xs ≠ [] ∧ (∀ x ∈ xs, SingularThing N x) ∧ N.jointlyProduces xs o effect

def A1IntrinsicallyContingent (x : M.Thing) : Prop :=
  ∃ yes no, N.intrinsicCaseAdmissible yes ∧ N.intrinsicCaseAdmissible no ∧
    N.intrinsicExists yes x ∧ ¬ N.intrinsicExists no x

def II_A1 : Prop := ∀ h, N.human h → ¬ M.SelfCause h ∧ A1IntrinsicallyContingent N h
def II_A2 : Prop := ∀ h, N.human h → N.thinks h
def II_A3 : Prop :=
  (∀ a x, N.affectionOfMind a x → ∃ i, N.ideaHeldBy i x ∧ N.affectIdeatum a (M.ideatum i)) ∧
    ∃ i x, N.ideaHeldBy i x ∧ ∀ a, ¬ N.nonIdeaThoughtOf a x
def II_A4 : Prop :=
  ∃ h x a b, N.human h ∧ M.Exists h ∧ a ≠ b ∧
    N.sensedAffection h x a ∧ N.sensedAffection h x b
def II_A5 : Prop := ∀ h x, N.human h → SingularThing N x → N.sensesOrPerceives h x →
  Body N x ∨ N.particularThought x

structure CoreLaws : Prop where
  d2 : D2Text N
  d3 : D3GlossText N
  d5 : D5GlossText N
  d6 : D6Text N
  a1 : II_A1 N
  a2 : II_A2 N
  a3 : II_A3 N
  a4 : II_A4 N
  a5 : II_A5 N

end EthicaPure.PartII

namespace EthicaPure

universe u

/-- Part II now sits over a source-only Part I model. No I.33, ExtendedModel,
or proof of an unestablished result is required to state its foundations. -/
structure SourceModel where
  I : EthicaPartI.CoreModel.{u}
  N : EthicaPartII.Vocabulary I.val
  II : PartII.CoreLaws N

section
variable (S : SourceModel)

/-- Only the second-part axiom is needed for the direct existential
non-self-causation claim. No general I.7 is assumed. -/
theorem humanIsNotSelfCaused (h : S.I.val.Thing) (human : S.N.human h) :
    ¬ S.I.val.SelfCause h :=
  (S.II.a1 h human).1

theorem humanThinks (h : S.I.val.Thing) (human : S.N.human h) :
    S.N.thinks h :=
  S.II.a2 h human

end
end EthicaPure
#print axioms EthicaPure.humanIsNotSelfCaused
#print axioms EthicaPure.humanThinks
