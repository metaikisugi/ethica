import Ethica.PartII.II04Audit
import Ethica.PartII.II07Corollaries

namespace EthicaPartII.Audit
open EthicaPartI.Audit

/-- Lift the concrete shared vocabulary to two idea tokens. On every
coordinate except the idea carrier, this retains the firstII model. -/
private def duplicateNature (w : Bool) (x : Nat) : Prop := w = false ∨ x ≠ 3

def duplicateIIVocab : Vocabulary duplicateIdeas where
  IntrinsicCase := Bool
  intrinsicCaseAdmissible _ := True
  intrinsicExists := duplicateNature
  intrinsicConceptAvailable := duplicateNature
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

private theorem duplicateBody : duplicateIIVocab.Body (3 : Nat) :=
  ⟨⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (3 : Nat) ≠ 0),rfl⟩,
    (0 : Nat),(1 : Nat),mixedGod,rfl,rfl,⟨(by decide : (3 : Nat) ≠ 0),rfl⟩,
      ⟨(by decide : (3 : Nat) ≠ 0),rfl⟩⟩

theorem duplicateIIPrimitiveLaws : duplicateIIVocab.CoreLaws := by
  classical
  constructor
  · intro x y
    constructor
    · intro setting w hw
      obtain ⟨present,absent⟩ := setting w hw
      have reverse (h : duplicateNature w y) : duplicateNature w x :=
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
  · refine ⟨(fun _ _ h => ⟨false,.inl h.2,h.1,rfl⟩),false,(1 : Nat),.inr rfl,?_⟩
    intro _ h
    exact (by decide : (1 : Nat) ≠ 3) h.2
  · exact ⟨(3 : Nat),(3 : Nat),(4 : Nat),(5 : Nat),rfl,trivial,
      (by decide : (4 : Nat) ≠ 5),⟨rfl,rfl,.inl rfl⟩,⟨rfl,rfl,.inr rfl⟩⟩
  · intro _ x _ _ seen
    have hx : x = (3 : Nat) := seen.2
    exact .inl (hx.symm ▸ duplicateBody)

/-- Shared vocabulary over a Part I Core model and all Part II Core laws,
with I.14c1, I.30, the II.3 conclusion for God, and fixed comprehensive
content, but without the II.4 conclusion. Not a claim about all Extended
bridges or about uniqueness readings other than numerical token identity. -/
theorem ii04FailsDespiteBothCoreAndUniformContent :
    ∃ S : EthicaPartI.CoreModel.{0}, ∃ N : Vocabulary S.val,
      N.CoreLaws ∧ S.val.I14c1Statement ∧ S.val.I30Statement ∧
      ∃ g : S.val.Thing, S.val.God g ∧
      (∃ i, N.comprehensiveIdeaOf i g ∧ S.val.ExistsNecessarily (N.ideaMode i) ∧
        S.val.InGod g (N.ideaMode i)) ∧
      (∀ i, N.comprehensiveIdeaOf i g → ∀ y,
        N.comprehensiveContent i y ↔
          (y = g ∨ S.val.inIntellectScope y ∧ S.val.followsFromNature g y)) ∧
      (∀ i j, N.comprehensiveIdeaOf i g → N.comprehensiveIdeaOf j g → ∀ y,
        N.comprehensiveContent i y ↔ N.comprehensiveContent j y) ∧
      ¬ (∃ i, N.comprehensiveIdeaOf i g ∧
        ∀ j, N.comprehensiveIdeaOf j g → i = j) := by
  refine ⟨duplicateIdeasCore,duplicateIIVocab,duplicateIIPrimitiveLaws,?_,?_,
    (0 : Nat),mixedGod,?_,?_,fun _ _ _ _ _ => Iff.rfl,?_⟩
  · exact ⟨(0 : Nat),trivial,mixedGod,fun _ _ substantial => substantial.1⟩
  · exact ⟨(0 : Nat),mixedGod,fun _ _ _ _ => ⟨(1 : Nat),rfl,trivial,.inl rfl⟩⟩
  · exact ⟨false,rfl,fun _ _ => trivial,
      .inr ⟨(by decide : (1 : Nat) ≠ 0),rfl⟩⟩
  · intro _ _ y
    constructor
    · intro _
      by_cases h : y = (0 : Nat)
      · exact Or.inl h
      · exact .inr ⟨h,rfl,h⟩
    · intro _; trivial
  · rintro ⟨i,_,each⟩
    exact Bool.noConfusion ((each false rfl).symm.trans (each true rfl))

/-- The same concrete model fails the matched-content separation clause
itself while all listed local inputs are held fixed. -/
theorem ii04DropContentSeparatesTokens :
    ∃ S : EthicaPartI.CoreModel.{0}, ∃ N : Vocabulary S.val, N.CoreLaws ∧
      ∃ g : S.val.Thing, S.val.God g ∧
      (∃ i, N.comprehensiveIdeaOf i g) ∧
      (∀ i j, N.comprehensiveIdeaOf i g → N.comprehensiveIdeaOf j g → ∀ y,
        N.comprehensiveContent i y ↔ N.comprehensiveContent j y) ∧
      ¬ (∀ i j, N.comprehensiveIdeaOf i g → N.comprehensiveIdeaOf j g →
        (∀ y, N.comprehensiveContent i y ↔ N.comprehensiveContent j y) → i = j) := by
  obtain ⟨S,N,laws,_,_,g,hg,ii03,_,uniform,falseII04⟩ :=
    ii04FailsDespiteBothCoreAndUniformContent
  obtain ⟨i,hi,_,_⟩ := ii03
  have existsIdea : ∃ j, N.comprehensiveIdeaOf j g := ⟨i,hi⟩
  exact ⟨S,N,laws,g,hg,existsIdea,uniform,fun sep =>
    falseII04 ((qualifiedII04BridgeIffUniqueIdea N g existsIdea uniform).mp sep)⟩

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.ii04FailsDespiteBothCoreAndUniformContent

#print axioms EthicaPartII.Audit.ii04DropContentSeparatesTokens
