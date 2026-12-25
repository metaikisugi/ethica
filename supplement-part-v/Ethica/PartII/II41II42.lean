import Ethica.PartII.II38ToII40

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M)

inductive KnowledgeKind
  | first | second | third
deriving DecidableEq

structure KnowledgeRoutes (_ : Vocabulary M) where
  learnedFromFragmentarySensation : M.Thing → M.Idea → Prop
  learnedFromSigns : M.Thing → M.Idea → Prop
  learnedFromCommonNotions : M.Thing → M.Idea → Prop
  proceedsFromAdequateAttributeEssence : M.Thing → M.Idea → Prop
  distinguishesBy : M.Thing → M.Idea → Prop

variable (V : KnowledgeRoutes N)

def IsKind (h : M.Thing) (i : M.Idea) : KnowledgeKind → Prop
  | .first => V.learnedFromFragmentarySensation h i ∨ V.learnedFromSigns h i
  | .second => V.learnedFromCommonNotions h i
  | .third => V.proceedsFromAdequateAttributeEssence h i

structure KnowledgeKindBridges (R : TruthBridges N) (E : ErrorVocabulary N R) : Prop where
  b41IncompleteFalseJudgmentArisesFromFirstOrigin :
    ∀ h i, E.judgmentFalseIn i h → IncompleteJudgment N E i h → IsKind N V h i .first
  b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea :
    ∀ h i, IsKind N V h i .second ∨ IsKind N V h i .third →
      N.perceivesOccurrenceIdea h i ∧ N.AdequateIdea i ∧ R.adequacyInMind i h
  b42DiscriminationRequiresAdequateAssessment :
    ∀ h i, V.distinguishesBy h i → N.AdequateIdea i
  b42AdequateDiscriminationExhaustsRationalAndIntuitiveRoutes :
    ∀ h i, V.distinguishesBy h i → N.AdequateIdea i →
      IsKind N V h i .second ∨ IsKind N V h i .third
  b42NoFirstOriginAloneSuffices :
    ∀ h i, IsKind N V h i .first →
      ¬ (IsKind N V h i .second ∨ IsKind N V h i .third) → ¬ N.AdequateIdea i

namespace Extended
variable (U : EthicaPartI.ExtendedModel) (T : ExtendedModel U)

theorem II41 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (R : TruthBridges T.val.val)
    (E : ErrorVocabulary T.val.val R) (X : ErrorBridges T.val.val E)
    (V : KnowledgeRoutes T.val.val) (K : KnowledgeKindBridges T.val.val V R E)
    (h : U.val.val.Thing) (hum : T.val.val.human h) (actual : U.val.val.Exists h) :
    ∀ i, (E.judgmentFalseIn i h → IsKind T.val.val V h i .first) ∧
      ((IsKind T.val.val V h i .second ∨ IsKind T.val.val V h i .third) → U.val.val.isTrueIdea i) := by
  intro i
  constructor
  · intro falseJudgment
    exact K.b41IncompleteFalseJudgmentArisesFromFirstOrigin h i falseJudgment
      (II35 U T R E X i h falseJudgment)
  · intro well
    obtain ⟨access,adequate,full⟩ := K.b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea h i well
    exact II34 U T H B P R h hum actual i access adequate full

end Extended

/-- What distinguishes truth is not 'whatever happened to give the
    right output'. This verifies the necessary route claim in the
    printed argument and does not promise universal decision power. -/
theorem II42 {R : TruthBridges N} {E : ErrorVocabulary N R} (K : KnowledgeKindBridges N V R E)
    (h : M.Thing) (i : M.Idea) :
    (V.distinguishesBy h i → IsKind N V h i .second ∨ IsKind N V h i .third) ∧
    (IsKind N V h i .first → ¬ (IsKind N V h i .second ∨ IsKind N V h i .third) → ¬ V.distinguishesBy h i) :=
  ⟨fun can => K.b42AdequateDiscriminationExhaustsRationalAndIntuitiveRoutes h i can
    (K.b42DiscriminationRequiresAdequateAssessment h i can),
   fun firstOnly noOther can => K.b42NoFirstOriginAloneSuffices h i firstOnly noOther
    (K.b42DiscriminationRequiresAdequateAssessment h i can)⟩

/-- The numerical example of II.40s2: the same result may be offered
    by different methods. Verified here only as an arithmetic result. -/
theorem fourthProportional123 :
    ∃ x : Nat, 1 * x = 2 * 3 ∧ ∀ y : Nat, 1 * y = 2 * 3 → y = x := by
  exact ⟨6,rfl,fun y hy => by simpa using hy⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II41
#print axioms EthicaPartII.II42
