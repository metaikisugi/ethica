import Ethica.PartII.Core
import Ethica.PartII.II01To03
import Ethica.JointFiniteModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

private def localNature (w : Bool) (x : Nat) : Prop := w = false ∨ x ≠ 3

def firstII : Vocabulary finiteAndInfinite where
  IntrinsicCase := Bool
  intrinsicCaseAdmissible _ := True
  intrinsicExists := localNature
  intrinsicConceptAvailable := localNature
  extendsAttribute a := a = (1 : Nat)
  human x := x = (3 : Nat)
  mind x := x = (3 : Nat)
  thinks x := x = (3 : Nat)
  formsConcept m _ := m = (3 : Nat)
  conceptFollowsThinking m _ := m = (3 : Nat)
  mindActsInConcept m _ := m = (3 : Nat)
  seeminglyReceivesFromIdeatum _ _ := False
  genuineIntrinsicIdeaMark _ := True
  hasIntrinsicIdeaMark _ _ := True
  timeNoLater _ _ := True
  intrinsicNatureFixesDurationEnd _ := False
  causesExistenceAlsoFixesDurationEnd _ _ := False
  morePerfection _ _ := False
  jointlyProduces members _ event := members = ([3,4] : List Nat) ∧ event = .operation (5 : Nat) ()
  nonIdeaThoughtOf a h := a = (4 : Nat) ∧ h = (3 : Nat)
  affectionOfMind a h := a = (4 : Nat) ∧ h = (3 : Nat)
  affectIdeatum a target := a = (4 : Nat) ∧ target = .existence (0 : Nat)
  ideaHeldBy _ m := m = (3 : Nat) ∨ m = (1 : Nat)
  sensedAffection h b a := h = (3 : Nat) ∧ b = (3 : Nat) ∧ (a = (4 : Nat) ∨ a = (5 : Nat))
  sensesOrPerceives h x := h = (3 : Nat) ∧ x = (3 : Nat)
  particularThought x := x = (1 : Nat) ∨ x = (2 : Nat)
  particularExtension x := x = (3 : Nat)
  ideaMode _ := (1 : Nat)
  comprehensiveIdeaOf _ g := g = (0 : Nat)
  comprehensiveContent _ _ := True
  conceptInvolvesAttribute _ a := a = (1 : Nat)
  formalEssenceInAttribute _ _ := False
  objectiveIncludedIn _ _ := False
  ideaRepresentsTemporalExistence _ _ := False
  ideaConnection _ _ := True
  formalCauseAsAttribute g a _ := g = (0 : Nat) ∧ a = (1 : Nat)

private theorem firstBody : firstII.Body (3 : Nat) :=
  ⟨⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (3 : Nat) ≠ 0),rfl⟩,
    (0 : Nat),(1 : Nat),mixedGod,rfl,rfl,⟨(by decide : (3 : Nat) ≠ 0),rfl⟩,
      ⟨(by decide : (3 : Nat) ≠ 0),rfl⟩⟩

theorem firstIICore : firstII.CoreLaws := by
  classical
  constructor
  · intro x y
    constructor
    · intro setting w hw
      obtain ⟨present,absent⟩ := setting w hw
      have reverse (h : localNature w y) : localNature w x :=
        Classical.byContradiction (fun nx => absent nx h)
      exact ⟨⟨reverse,present⟩,⟨reverse,present⟩⟩
    · intro deps w hw
      have h := (deps w hw).1
      exact ⟨h.mpr,fun no yes => no (h.mp yes)⟩
  · intro _ _ h; exact h.1
  · intro _ _ _ _ _ _ no; exact no
  · intro _ _; exact Iff.rfl
  · intro x h
    have eq : x = (3 : Nat) := h
    subst x
    exact ⟨(by decide : (3 : Nat) ≠ 0), false,true,trivial,trivial,.inl rfl,
      (fun alt => alt.elim Bool.noConfusion (fun ne => ne rfl))⟩
  · intro _ h; exact h
  · refine ⟨(fun _ _ h => ⟨(),.inl h.2,h.1,rfl⟩),(),(1 : Nat),.inr rfl,?_⟩
    intro _ h
    exact (by decide : (1 : Nat) ≠ 3) h.2
  · exact ⟨(3 : Nat),(3 : Nat),(4 : Nat),(5 : Nat),rfl,trivial,
      (by decide : (4 : Nat) ≠ 5),⟨rfl,rfl,.inl rfl⟩,⟨rfl,rfl,.inr rfl⟩⟩
  · intro _ x _ _ seen
    have hx : x = (3 : Nat) := seen.2
    exact .inl (hx.symm ▸ firstBody)

/-- A concrete inhabitant of the shared I+II foundational part. This
    witnesses local nondetermination under II.A1 while 3 is still present
    in every complete admissible world of Part I. -/
def firstIIModel : CoreModel mixedExtended := ⟨firstII,firstIICore⟩
theorem localAndGlobalExistenceAreDifferent :
    firstII.A1IntrinsicallyContingent (3 : Nat) ∧
      finiteAndInfinite.ExistsNecessarily (3 : Nat) :=
  ⟨((firstIICore.a1 (3 : Nat)) rfl).2,fun _ _ => trivial⟩

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.localAndGlobalExistenceAreDifferent

namespace EthicaPartII.Audit
open EthicaPartI.Audit

private theorem mixedModeAt (n : Nat) (nz : n ≠ 0) : finiteAndInfinite.Mode n :=
  ⟨(0 : Nat),⟨rfl,rfl⟩,nz,rfl⟩

theorem firstIIBridges : BridgeAxioms firstII := by
  constructor
  · intro _ _ _ _
    exact ⟨(1 : Nat),trivial,mixedModeAt 1 (by decide),.inl rfl⟩
  · intro a x thought assigned
    refine ⟨assigned.2,?_⟩
    intro y hy
    rcases hy with one | two
    · exact ⟨fun z => (by decide : (1 : Nat) ≠ 0) (one.symm.trans z),assigned.2⟩
    · exact ⟨fun z => (by decide : (2 : Nat) ≠ 0) (two.symm.trans z),assigned.2⟩
  · intro h x a affect
    have x3 : x = (3 : Nat) := affect.2.1
    exact ⟨trivial,x3.symm ▸ mixedModeAt 3 (by decide),x3⟩
  · intro a x thought assigned
    exact ⟨assigned.2,fun y hy =>
      ⟨fun z => (by decide : (3 : Nat) ≠ 0) (hy.symm.trans z),assigned.2⟩⟩
  · intro g _ hg _ _ _
    exact ⟨(),hg.1.1,hg.1.1,mixedModeAt 1 (by decide)⟩

  · intro _ _ _; exact ⟨(1 : Nat),rfl,trivial⟩
  · intro g i a hg _ _ _ _ x
    constructor
    · intro _
      classical
      by_cases xz : x = (0 : Nat)
      · exact .inl (xz.trans hg.1.1.symm)
      · exact .inr ⟨xz,hg.1.1,xz⟩
    · intro _; trivial
  · intro _ i j _ _ _ _
    cases i; cases j; rfl
  · intro i _; exact ⟨mixedModeAt 1 (by decide),.inl rfl⟩
  · intro _ _ h; exact h.2
  · intro _ a ha _ b different hb
    exact different (hb.trans ha.symm)
  · intro _ _ _ hg _ xa _; exact ⟨hg.1.1,xa.2⟩
  · intro _ _ _ h; exact h.2
  · intro _ _ _ _ _ _ _; trivial
  · intro c _ _ _ ic _ _
    have cz : c = (0 : Nat) := EthicaTarget.existence.inj ic.symm
    exact .inl cz

def firstIIExtended : ExtendedModel mixedExtended :=
  ⟨firstIIModel,firstIIBridges⟩

theorem mixedIAndII03Concrete :
    finiteAndInfinite.God (0 : Nat) ∧
    ∃ i, firstII.comprehensiveIdeaOf i (0 : Nat) ∧
      finiteAndInfinite.ExistsNecessarily (firstII.ideaMode i) ∧
      finiteAndInfinite.InGod (0 : Nat) (firstII.ideaMode i) :=
  ⟨mixedGod,Extended.II03 mixedExtended firstIIExtended (0 : Nat) mixedGod⟩

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.mixedIAndII03Concrete
