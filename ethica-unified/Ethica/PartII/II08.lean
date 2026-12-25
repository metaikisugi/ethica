import Ethica.PartII.II07Corollaries
import Ethica.PartII.II04Audit

namespace EthicaPartII.Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

/-- II.8 is a correspondence for the *formal essence* of a possibly
    nonactual individual, not its existence in time. The exact
    representers and the two readings of containment are explicit. -/
theorem II08Conditional (B : ContainmentBridges T.val.val)
    (g x : S.val.val.Thing) (root i : S.val.val.Idea)
    (hg : S.val.val.God g) (whole : T.val.val.comprehensiveIdeaOf root g)
    (ri : S.val.val.ideatum root = .existence g)
    (rj : S.val.val.ideatum i = .essence x) :
    (∃ a, S.val.val.AttributeOf a g ∧ T.val.val.formalEssenceInAttribute x a) ↔
      T.val.val.objectiveIncludedIn i root :=
  ((B.b08FormalEssenceContainmentMatchesEssentialProduction g x hg).symm.trans
    (II07Tagged S T g (.essence x) root i ri rj)).trans
    (B.b08ObjectiveContainmentMatchesLinkedIdeas g x root i hg whole ri rj).symm

/-- Distinguish further existence-content for a durational object from
    the bare formal essence just linked. -/
theorem II08cConditional (B : ContainmentBridges T.val.val)
    (g x : S.val.val.Thing) (root i : S.val.val.Idea)
    (hg : S.val.val.God g) (whole : T.val.val.comprehensiveIdeaOf root g)
    (ri : S.val.val.ideatum root = .existence g)
    (rj : S.val.val.ideatum i = .essence x)
    (contained : ∃ a, S.val.val.AttributeOf a g ∧ T.val.val.formalEssenceInAttribute x a) :
    T.val.val.objectiveIncludedIn i root ∧
      (S.val.val.Exists x → (∃ l r, T.val.val.Duration x l r) →
        T.val.val.ideaRepresentsTemporalExistence i x) :=
  ⟨(II08Conditional S T B g x root i hg whole ri rj).mp contained,
    fun actual dur => B.b08DurationRequiresFurtherRepresentationalContent x i actual dur rj⟩

end EthicaPartII.Extended
#print axioms EthicaPartII.Extended.II08Conditional

namespace EthicaPartII.Audit
open EthicaPartI.Audit

/-- Core model with two idea tokens and a nonactual target for one
    essence-idea. Only the indicated fragment is claimed here; the
    model is not asserted to satisfy the full Part I bridges. -/
def nonactualEssenceBearer : EthicaPartI := { finiteAndInfinite with
  Idea := Bool
  existsIn _ x := x ≠ (5 : Nat)
  ideaInIntellect _ _ := True
  ideaUnderAttribute _ _ := True
  isTrueIdea _ := True
  ideatum i := if i then .essence (5 : Nat) else .existence (0 : Nat)
  agreesWith _ _ := True
  advancesKnowledgeOfIntellection _ _ := True
}

def nonactualEssenceCore : EthicaPartI.CoreModel :=
  ⟨nonactualEssenceBearer,by
     have h := mixedCore
     exact ⟨h.d1,h.d2Cross,h.d3,h.d5,(fun x _ => h.a1 x trivial),
       h.a2,h.a3,h.a4,h.a5,(fun _ _ => trivial),h.a7⟩⟩

private def localNature (w : Bool) (x : Nat) : Prop := w = false ∨ x ≠ 3

def modelOfNonactualEssence : Vocabulary nonactualEssenceBearer where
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
  ideaMode i := if (show Bool from i) then (2 : Nat) else (1 : Nat)
  comprehensiveIdeaOf i g := i = false ∧ g = (0 : Nat)
  comprehensiveContent _ _ := True
  conceptInvolvesAttribute _ a := a = (1 : Nat)
  formalEssenceInAttribute _ a := a = (1 : Nat)
  objectiveIncludedIn i root := i = true ∧ root = false
  ideaRepresentsTemporalExistence _ x := x ≠ (5 : Nat)
  ideaConnection root _ := root = false
  formalCauseAsAttribute g a _ := g = (0 : Nat) ∧ a = (1 : Nat)

theorem modelContainmentBridges : ContainmentBridges modelOfNonactualEssence := by
  constructor
  · intro g x hg
    exact ⟨fun _ => ⟨(1 : Nat),hg.1.1,rfl⟩,fun _ => .inl hg.1.1⟩
  · intro g x root i hg whole ri rj
    have hi : i = true := by
      cases i
      · cases rj
      · rfl
    exact ⟨And.right,fun e => ⟨hi,e⟩⟩
  · intro _ _ actual _ _; exact actual

theorem ii08ContainmentWithoutActualTarget :
    modelOfNonactualEssence.objectiveIncludedIn true false ∧
      (∃ a, nonactualEssenceCore.val.AttributeOf a (0 : Nat) ∧
        modelOfNonactualEssence.formalEssenceInAttribute (5 : Nat) a) ∧
      nonactualEssenceCore.val.ideatum true = .essence (5 : Nat) ∧
        ¬ nonactualEssenceCore.val.Exists (5 : Nat) :=
  ⟨⟨rfl,rfl⟩,⟨(1 : Nat),rfl,rfl⟩,rfl,fun no => no rfl⟩

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.ii08ContainmentWithoutActualTarget
