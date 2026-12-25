import Ethica.PartII.II32ToII34

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M)

structure ErrorVocabulary (R : TruthBridges N) where
  judgmentFalseIn : M.Idea → M.Thing → Prop
  totalIgnoranceIn : M.Idea → M.Thing → Prop
  requiredCorrectiveIdea : M.Idea → M.Idea → Prop
  particularMindView : M.Idea → M.Thing → Prop
  judgmentUsesCompleteScope : M.Idea → M.Thing → Prop

variable {R : TruthBridges N} (E : ErrorVocabulary N R)

def IncompleteJudgment (i : M.Idea) (h : M.Thing) : Prop :=
  N.perceivesOccurrenceIdea h i ∧
    ∃ k, E.requiredCorrectiveIdea i k ∧ ¬ N.perceivesOccurrenceIdea h k

structure ErrorBridges : Prop where
  b35FalsityPartition :
    ∀ i h, E.judgmentFalseIn i h →
      (∃ x, R.positiveFormOfError x i) ∨ E.totalIgnoranceIn i h ∨ IncompleteJudgment N E i h
  b35FalseJudgmentNotPureIgnorance :
    ∀ i h, E.judgmentFalseIn i h → ¬ E.totalIgnoranceIn i h
  b36CompleteJudgmentUsesDivineIdea :
    ∀ i h, E.judgmentUsesCompleteScope i h → R.referredToGodAsComplete i
  b36TrueIdeaInCompleteJudgmentExcludesFalsity :
    ∀ i h, E.judgmentUsesCompleteScope i h → M.isTrueIdea i → ¬ E.judgmentFalseIn i h
  b36NonDivineFalseJudgmentUsesParticularScope :
    ∀ i h, E.judgmentFalseIn i h → ¬ E.judgmentUsesCompleteScope i h → E.particularMindView i h

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II35 (R : TruthBridges T.val.val) (E : ErrorVocabulary T.val.val R)
    (X : ErrorBridges T.val.val E) (i : S.val.val.Idea) (h : S.val.val.Thing)
    (bad : E.judgmentFalseIn i h) : IncompleteJudgment T.val.val E i h := by
  rcases X.b35FalsityPartition i h bad with positive | zero | partialKnowledge
  · obtain ⟨x,hx⟩ := positive
    exact False.elim (II33 S T R ⟨x,i,hx⟩)
  · exact False.elim (X.b35FalseJudgmentNotPureIgnorance i h bad zero)
  · exact partialKnowledge

/-- A false judgment is scoped to one mind, without denying that its
    formal idea-mode is still a mode in God and causally invariant.
    We compare the same divine order, not every counterfactual order. -/
theorem II36 (R : TruthBridges T.val.val) (E : ErrorVocabulary T.val.val R)
    (X : ErrorBridges T.val.val E)
    (i : S.val.val.Idea) (h : S.val.val.Thing) (actual : S.val.val.Exists (T.val.val.ideaMode i))
    (w v : S.val.val.Case) (hw : S.val.val.isCase w) (hv : S.val.val.isCase v)
    (ord : S.val.val.sameDivineOrder w v) :
    (∃ g a, S.val.val.God g ∧ S.val.val.InGod g (T.val.val.ideaMode i) ∧
      S.val.val.thoughtAttribute a ∧
      T.val.val.formalCauseAsAttribute g a (.existence (T.val.val.ideaMode i))) ∧
    (S.val.val.existsIn w (T.val.val.ideaMode i) ↔ S.val.val.existsIn v (T.val.val.ideaMode i)) ∧
    (∀ o, S.val.val.DeterminateIn w (T.val.val.ideaMode i) o ↔
          S.val.val.DeterminateIn v (T.val.val.ideaMode i) o) ∧
    (E.judgmentFalseIn i h → E.particularMindView i h) := by
  obtain ⟨g,hg,_,inGod,_⟩ := EthicaPartI.Extended.I15 S
  obtain ⟨a,thought,cause,_⟩ := II05 S T g i hg actual
  obtain ⟨_,_,same⟩ := EthicaPartI.Extended.I29 S
  have invariant := same (T.val.val.ideaMode i) actual w v hw hv ord
  exact ⟨⟨g,a,hg,(inGod _ actual).1,thought,cause⟩,invariant.1,fun o => (invariant.2 o).1,
    fun bad => X.b36NonDivineFalseJudgmentUsesParticularScope i h bad
      (fun full => X.b36TrueIdeaInCompleteJudgmentExcludesFalsity i h full
        (II32 S T R i (X.b36CompleteJudgmentUsesDivineIdea i h full)) bad)⟩

end Extended

/-- Commonality must carry modal content: a shared feature is not
    bound exclusively to a particular individual in conception. -/
structure CommonalityVocabulary where
  hasFeature : M.Thing → M.Thing → Prop -- feature, bearer
  partOf : M.Thing → M.Thing → Prop -- part, whole
  featureConceivedWhenBearerIs :
    ∀ a x w, hasFeature a x → N.intrinsicCaseAdmissible w →
      N.intrinsicConceptAvailable w x → N.intrinsicConceptAvailable w a

variable (C : CommonalityVocabulary N)

def CommonInFamily (scope : M.Thing → Prop) (a : M.Thing) : Prop :=
  (∀ x, scope x → C.hasFeature a x) ∧
  (∀ x p, scope x → C.partOf p x → (C.hasFeature a p ↔ C.hasFeature a x))

def ConceptCanBeSeparatedInsideFamily (scope : M.Thing → Prop) (x : M.Thing) : Prop :=
  ∃ w y, N.intrinsicCaseAdmissible w ∧ scope y ∧ y ≠ x ∧
    N.intrinsicConceptAvailable w y ∧ ¬ N.intrinsicConceptAvailable w x

theorem II37 (scope : M.Thing → Prop) (a x : M.Thing) (shared : CommonInFamily N C scope a)
    (independent : ConceptCanBeSeparatedInsideFamily N scope x) :
    ¬ N.EssentialByDoubleDependence a x := by
  intro ess
  obtain ⟨w,y,hw,hy,_,present,absent⟩ := independent
  exact absent ((ess w hw).2.mpr (C.featureConceivedWhenBearerIs a y w (shared.1 y hy) hw present))

/-- Universal extensional frequency doesn't guarantee the required
    modal separation, even with two numerically distinct members. -/
theorem sharingDoesNotForceModalSeparation :
    ∃ has : Bool → Prop, ∃ available : Bool → Bool → Prop,
      (∀ x, has x) ∧ (∀ w, available w false ↔ available w true) :=
  ⟨fun _ => True,fun w _ => w = true,fun _ => trivial,fun _ => Iff.rfl⟩

/-- A II.35s-style finite fixture. The phenomenal cue continues
    after the corrective idea is available. No claim about the actual
    distance of the sun or a physiological mechanism is needed. -/
theorem unchangedAppearanceCanOutlastCorrectedError :
    ∃ appears correction error : Bool → Prop,
      appears false ∧ appears true ∧ ¬ correction false ∧ correction true ∧
      (∀ t, error t ↔ appears t ∧ ¬ correction t) ∧ error false ∧ ¬ error true := by
  let appears : Bool → Prop := fun _ => True
  let correction : Bool → Prop := fun t => t = true
  let error : Bool → Prop := fun t => appears t ∧ ¬ correction t
  exact ⟨appears, correction, error,trivial,trivial,Bool.noConfusion,rfl,fun _ => Iff.rfl,
    ⟨trivial,Bool.noConfusion⟩,fun bad => bad.2 rfl⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II35
#print axioms EthicaPartII.Extended.II36
#print axioms EthicaPartII.II37
