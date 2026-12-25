import Ethica.Pure.ParallelOrder
import Ethica.Pure.ConcreteModelAudit

namespace EthicaPure.Audit
open EthicaPartI EthicaPartI.Audit EthicaPartII.Audit

def twoBodiesFacts : EthicaPartI := { finiteAndInfinite with
  Idea := Bool
  ideatum i := if i then .existence (3 : Nat) else .existence (4 : Nat)
  agreesWith _ _ := True
  ideaInIntellect _ _ := True
  ideaUnderAttribute _ _ := True
  isTrueIdea _ := True
  advancesKnowledgeOfIntellection _ _ := True }

def twoBodiesCore : EthicaPartI.CoreModel :=
  ⟨twoBodiesFacts,⟨mixedCore.d1,mixedCore.d2Cross,mixedCore.d3,mixedCore.d5,
    mixedCore.a1,mixedCore.a2,mixedCore.a3,mixedCore.a4,mixedCore.a5,
    fun _ _ => trivial,mixedCore.a7⟩⟩

private def localNature (w : Bool) (x : Nat) : Prop := w = false ∨ x ≠ 3

def twoBodiesVocabulary : EthicaPartII.Vocabulary twoBodiesFacts where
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
  affectIdeatum a target := a = (4 : Nat) ∧ target = .existence (3 : Nat)
  ideaHeldBy _ m := m = (3 : Nat) ∨ m = (1 : Nat)
  sensedAffection h b a := h = (3 : Nat) ∧ b = (3 : Nat) ∧ (a = (4 : Nat) ∨ a = (5 : Nat))
  sensesOrPerceives h x := h = (3 : Nat) ∧ x = (3 : Nat)
  particularThought x := x = (1 : Nat) ∨ x = (2 : Nat)
  particularExtension x := x = (3 : Nat) ∨ x = (4 : Nat)
  ideaMode _ := (1 : Nat)
  comprehensiveIdeaOf _ g := g = (0 : Nat)
  comprehensiveContent _ _ := True
  conceptInvolvesAttribute _ a := a = (1 : Nat)
  formalEssenceInAttribute _ _ := False
  objectiveIncludedIn _ _ := False
  ideaRepresentsTemporalExistence _ _ := False
  ideaConnection _ _ := False
  formalCauseAsAttribute g a _ := g = (0 : Nat) ∧ a = (1 : Nat)


private theorem bodyThreeOrFour (n : Nat) (either : n = 3 ∨ n = 4) :
    PartII.Body twoBodiesVocabulary n := by
  have nz : n ≠ 0 := by
    rcases either with e | e <;> subst n <;> decide
  exact ⟨⟨(0 : Nat),⟨rfl,rfl⟩,nz,rfl⟩,(0 : Nat),(1 : Nat),mixedGod,rfl,rfl,⟨nz,rfl⟩,
    ⟨nz,rfl⟩⟩

def twoBodiesSource : EthicaPure.SourceModel where
  I := twoBodiesCore
  N := twoBodiesVocabulary
  II := by
    refine ⟨firstIICore.d2,?_,firstIICore.d5,firstIICore.d6,firstIICore.a1,firstIICore.a2,
      ?_,firstIICore.a4,?_⟩
    · intro _ _ h; exact h.1
    · refine ⟨(fun _ _ h => ⟨true,.inl h.2,h.1,rfl⟩),true,(1 : Nat),.inr rfl,?_⟩
      intro _ h
      exact (by decide : (1 : Nat) ≠ 3) h.2
    · intro _ x _ _ seen
      have eq : x = (3 : Nat) := seen.2
      subst x
      exact .inl (bodyThreeOrFour 3 (.inl rfl))

def twoBodiesSystem : EthicaPure.System where
  toSourceModel := twoBodiesSource
  affect := {
    causallyContributes := fun a b => a = b
    clearFromCauseAlone := fun a b => a = b
    effectIn := fun a b => a = b
    isBodilyModificationOf := fun a b => a = b
    ideaOfModification := fun _ _ => True
    capacityAt := fun _ t => if (show Bool from t) then 1 else 0
    supportsExercise := fun a b => a = b
    impedesExercise := fun _ _ => False
    bodilyChangeBetween := fun _ t u => t ≠ u
    preservesTrace := fun a b _ _ => a = b
    preservesImage := fun a b _ _ => a = b
  }
  externallyAttributed _ c e _ := c = e
  enjoyed h e _ := h = e
  saddened _ _ _ := False
  useful h e := h = e
  knowsUtility h e := h = e
  obstruction _ _ _ := False
  knowsObstruction _ _ _ := False

def beforeBody : System.BodilyPresentation twoBodiesSystem :=
  ⟨(4 : Nat),false,bodyThreeOrFour 4 (.inr rfl),rfl⟩
def afterBody : System.BodilyPresentation twoBodiesSystem :=
  ⟨(3 : Nat),true,bodyThreeOrFour 3 (.inl rfl),rfl⟩

theorem concretePairedCausalSequence :
    beforeBody.body ≠ afterBody.body ∧ beforeBody.idea ≠ afterBody.idea ∧
    twoBodiesSource.I.val.Exists beforeBody.body ∧ twoBodiesSource.I.val.Exists afterBody.body ∧
    System.Path twoBodiesSystem.presentedMentalEdge beforeBody afterBody ∧
    ¬ twoBodiesSource.N.ideaConnection beforeBody.idea afterBody.idea := by
  refine ⟨(by decide : (4 : Nat) ≠ 3),Bool.noConfusion,trivial,trivial,?_,id⟩
  apply (twoBodiesSystem.v01FiniteOrderOnPairedPresentations beforeBody afterBody).mpr
  exact .one (.inr ⟨Nat.le_refl _,.inl rfl⟩)

end EthicaPure.Audit
#print axioms EthicaPure.Audit.concretePairedCausalSequence
