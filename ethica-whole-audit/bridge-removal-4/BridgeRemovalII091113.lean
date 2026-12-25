import Ethica.PartII.II09
import Ethica.PartII.II11Audit
import Ethica.PartII.II13Audit

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def finiteTargetModel : EthicaPartI :=
  { finiteAndInfinite with ideatum _ := .existence (3 : Nat) }

private def finiteTargetNature (w : Bool) (x : Nat) : Prop := w = false ∨ x ≠ 3

def singleFiniteModeIdea : Vocabulary finiteTargetModel where
  IntrinsicCase := Bool
  intrinsicCaseAdmissible _ := True
  intrinsicExists := finiteTargetNature
  intrinsicConceptAvailable := finiteTargetNature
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
  affectIdeatum a target := a = (4 : Nat) ∧ target = .existence (3 : Nat)
  ideaHeldBy _ m := m = (3 : Nat) ∨ m = (1 : Nat)
  sensedAffection h b a := h = (3 : Nat) ∧ b = (3 : Nat) ∧ (a = (4 : Nat) ∨ a = (5 : Nat))
  sensesOrPerceives h x := h = (3 : Nat) ∧ x = (3 : Nat)
  particularThought x := x = (1 : Nat) ∨ x = (2 : Nat)
  particularExtension x := x = (3 : Nat)
  ideaMode _ := (3 : Nat)
  comprehensiveIdeaOf _ g := g = (0 : Nat)
  comprehensiveContent _ _ := True
  conceptInvolvesAttribute _ a := a = (1 : Nat)
  formalEssenceInAttribute _ _ := False
  objectiveIncludedIn _ _ := False
  ideaRepresentsTemporalExistence _ _ := False
  ideaConnection _ _ := False
  formalCauseAsAttribute g a _ := g = (0 : Nat) ∧ a = (1 : Nat)

theorem finiteTargetCoreI : finiteTargetModel.CoreLaws :=
  ⟨mixedCore.d1,mixedCore.d2Cross,mixedCore.d3,mixedCore.d5,mixedCore.a1,
    mixedCore.a2,mixedCore.a3,mixedCore.a4,mixedCore.a5,
    (fun _ _ => trivial),mixedCore.a7⟩

theorem singleFiniteModeIdeaCore : singleFiniteModeIdea.CoreLaws := by
  refine ⟨firstIICore.d2,firstIICore.d3,firstIICore.d5,firstIICore.d6,
    firstIICore.a1,firstIICore.a2,?_,firstIICore.a4,firstIICore.a5⟩
  refine ⟨(fun _ _ h => ⟨(),.inl h.2,h.1,rfl⟩),(),(1 : Nat),.inr rfl,?_⟩
  intro _ h
  exact (by decide : (1 : Nat) ≠ 3) h.2

/-- There is a finite operative idea, and full I.28 holds for the
things. Its ideas realize only one formal mode. Hence the chain
statement fails even with finite formal modes and both cores. -/
theorem ii09DropPredecessorIdeaBearer :
    let M := finiteTargetModel
    let N := singleFiniteModeIdea
    M.CoreLaws ∧ N.CoreLaws ∧ M.I28Statement ∧
    (∀ (c : M.Thing) (t : EthicaTarget M.Thing M.Operation) (i j : M.Idea),
      M.ideatum i = .existence c → M.ideatum j = t →
      (M.causes c t ↔ N.ideaConnection i j)) ∧
    (∀ i, ActualSingularIdea i → M.FiniteDeterminate (N.ideaMode i)) ∧
    ∃ z : OperativeIdeaState N false,
      ¬ (∃ seq : Nat → OperativeIdeaState N false,
        seq 0 = z ∧ ∀ k, FormalIdeaPredecessor N false (seq (k+1)) (seq k)) := by
  have finite3 : finiteTargetModel.FiniteDeterminate (3 : Nat) := mixedModelHasActualGodAndBothTiers.2.2.2.2.2.2.2
  refine ⟨finiteTargetCoreI,singleFiniteModeIdeaCore,EthicaPartI.Extended.I28 mixedExtended,?_,
    fun _ _ => finite3,⟨((),()),⟨(3 : Nat),rfl,finite3⟩,trivial⟩,?_⟩
  · intro c t i j ri rj
    have c3 : c = (3 : Nat) := (EthicaTarget.existence.inj ri).symm
    have t3 : t = .existence (3 : Nat) := rj.symm
    subst c
    subst t
    constructor
    · rintro (zero | localStep)
      · exact (by decide : (3 : Nat) ≠ 0) zero
      · rcases localStep.2 with next | exceptional
        · exact (by decide : (3 : Nat) ≠ 4) next
        · exact (by decide : (3 : Nat) ≠ 4) exceptional.1
    · exact False.elim
  · rintro ⟨seq,_,prev⟩
    exact (prev 0).1 rfl

/-- The prior model establishes both I/II basic and earlier bridge
records and II.10 human-essence bridges, but II.11 itself fails.
The actual constitutive idea and its actual existence target are present. -/
theorem ii11WholeConclusionFailsInEarlyExtendedModel :
    (∃ T : ExtendedModel mixedExtended, T.val.val = noFinitePrimaryObject) ∧
    HumanEssenceBridges noFinitePrimaryObject ∧
    noFinitePrimaryObject.human (3 : Nat) ∧ finiteAndInfinite.Exists (3 : Nat) ∧
    (∀ h s g a, noFinitePrimaryObject.human h → finiteAndInfinite.Exists h →
      noFinitePrimaryObject.thinks h → noFinitePrimaryObject.EssentialByDoubleDependence s h →
      finiteAndInfinite.God g → finiteAndInfinite.AttributeOf a g →
      finiteAndInfinite.expressesAttributeDeterminately s a →
      (∀ affect, noFinitePrimaryObject.affectionOfMind affect h →
        ∃ i, noFinitePrimaryObject.ideaHeldBy i h ∧
          noFinitePrimaryObject.affectIdeatum affect (finiteAndInfinite.ideatum i)) →
      ∃ i, noFinitePrimaryObject.primaryIdeaFor i h ∧
        finiteAndInfinite.Exists (noFinitePrimaryObject.ideaMode i)) ∧
    (∀ h i, noFinitePrimaryObject.primaryIdeaFor i h →
      finiteAndInfinite.Exists (noFinitePrimaryObject.ideaMode i) →
      ∃ x, finiteAndInfinite.ideatum i = .existence x ∧ finiteAndInfinite.Exists x) ∧
    ¬ (∃ i x, noFinitePrimaryObject.primaryIdeaFor i (3 : Nat) ∧
      finiteAndInfinite.Exists (noFinitePrimaryObject.ideaMode i) ∧
      finiteAndInfinite.ideatum i = .existence x ∧ finiteAndInfinite.FiniteDeterminate x) := by
  refine ⟨⟨noFinitePrimaryObjectExtended,rfl⟩,noFinitePrimaryObjectHasHumanEssence,rfl,trivial,?_,?_,?_⟩
  · intro h _ _ _ hh _ _ _ _ _ _ _
    exact ⟨(),hh,trivial⟩
  · intro _ _ _ _
    exact ⟨(0 : Nat),rfl,trivial⟩
  · rintro ⟨i,x,_,_,rx,hx⟩
    exact ii11ActualPrimaryDoesNotForceFiniteTarget.2.2.2 ⟨i,x,rx,hx⟩

/-- A pair of distinct direct objects is enough to falsify the entire
II.13 consequent, independent of choice of the proposed body. -/
theorem ii13WholeConclusionFailsInDiagnosticGapModel :
    ∃ K : CoreModel mixedExtended, ∃ h g,
      K.val.human h ∧ finiteAndInfinite.Exists h ∧ finiteAndInfinite.God g ∧
      ¬ (∃ b aff j, K.val.Body b ∧ finiteAndInfinite.FiniteDeterminate b ∧
        K.val.sensedAffection h b aff ∧ K.val.primaryIdeaFor j h ∧
        finiteAndInfinite.ideatum j = .existence b ∧ K.val.directMindObject h b ∧
        (∀ x, K.val.directMindObject h x → x = b)) := by
  obtain ⟨K,h,b,x,hh,_,bd,xd,ne,_,_,_⟩ := ii13I36DoesNotGiveDiagnosticPerception
  refine ⟨K,h,(0 : Nat),hh,trivial,mixedGod,?_⟩
  rintro ⟨candidate,_,_,_,_,_,_,_,only⟩
  exact ne ((only.2 x xd).trans (only.2 b bd).symm)

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.ii09DropPredecessorIdeaBearer
#print axioms EthicaPartII.Audit.ii11WholeConclusionFailsInEarlyExtendedModel
#print axioms EthicaPartII.Audit.ii13WholeConclusionFailsInDiagnosticGapModel
