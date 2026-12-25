import Ethica.PartII.II41II42

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M)

structure CertaintyBridges (R : TruthBridges N) where
  certainOf : M.Thing → M.Idea → Prop
  hasTruthInThisPerspective : M.Thing → M.Idea → Prop
  b43TrueInUsIsAdequate :
    ∀ h i, N.perceivesOccurrenceIdea h i → M.isTrueIdea i → hasTruthInThisPerspective h i →
      N.AdequateIdea i ∧ R.adequacyInMind i h
  b43ReflectiveIdeaPreservesAdequacyAndScope :
    ∀ h i, N.divineIdeaQuaMind i h → N.AdequateIdea i → R.adequacyInMind i h →
      ∃ k, M.ideatum k = .existence (N.ideaMode i) ∧ N.divineIdeaQuaMind k h ∧
        N.AdequateIdea k ∧ R.adequacyInMind k h
  b43AccessibleTrueReflectionGivesCertainty :
    ∀ h i k, M.ideatum k = .existence (N.ideaMode i) →
      N.perceivesOccurrenceIdea h k → N.AdequateIdea k → M.isTrueIdea k → certainOf h i

structure NecessityViewBridges (V : KnowledgeRoutes N) where
  perceivesAsNecessary : M.Thing → M.Idea → Prop
  b44AgreementWithInvariantOrderIsRecognizedAsNecessary :
    ∀ h i x, IsKind N V h i .second → M.ideatum i = .existence x →
      M.agreesWith i (M.ideatum i) →
      (∀ w v, M.isCase w → M.isCase v → M.sameDivineOrder w v →
        (M.existsIn w x ↔ M.existsIn v x)) → perceivesAsNecessary h i

structure EssenceInvolvementBridges where
  representsActualEssence : M.Idea → M.Thing → Prop
  involvesAttributeConcept : M.Idea → M.Attribute → Prop
  involvesEternalInfiniteDivineEssence : M.Idea → M.Thing → Prop
  b45ActualModeHasAttributedEssenceIdea :
    ∀ g x i, M.God g → M.FiniteDeterminate x → M.ideatum i = .existence x →
      M.InGod g x → ∃ a, M.AttributeOf a g ∧ M.ofAttribute x a ∧ M.Mode x ∧ representsActualEssence i x
  b45KnowledgeOfEffectUnderAttributeInvolvesAttribute :
    ∀ g x a i, M.ideatum i = .existence x → representsActualEssence i x →
      N.formalCauseAsAttribute g a (.existence x) →
      M.dependsForKnowledge (.existence x) g → involvesAttributeConcept i a
  b45AttributeConveysDivineEssence :
    ∀ g a i, M.God g → M.AttributeOf a g → M.AttributeEternal a g →
      involvesAttributeConcept i a → involvesEternalInfiniteDivineEssence i g

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II43 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (R : TruthBridges T.val.val) (C : CertaintyBridges T.val.val R)
    (h : S.val.val.Thing) (hh : T.val.val.human h) (actual : S.val.val.Exists h)
    (i : S.val.val.Idea) (seen : T.val.val.perceivesOccurrenceIdea h i)
    (truth : S.val.val.isTrueIdea i) (localTruth : C.hasTruthInThisPerspective h i) :
    C.certainOf h i ∧ ∃ k, S.val.val.ideatum k = .existence (T.val.val.ideaMode i) ∧
      T.val.val.perceivesOccurrenceIdea h k ∧ S.val.val.isTrueIdea k := by
  obtain ⟨ad,full⟩ := C.b43TrueInUsIsAdequate h i seen truth localTruth
  have scope := (II11c S T H B P h hh actual).2
  obtain ⟨k,rk,qua,ak,fk⟩ := C.b43ReflectiveIdeaPreservesAdequacyAndScope h i
    ((scope i).mpr seen) ad full
  have pk := (scope k).mp qua
  have tk := II34 S T H B P R h hh actual k pk ak fk
  exact ⟨C.b43AccessibleTrueReflectionGivesCertainty h i k rk pk ak tk,k,rk,pk,tk⟩

theorem II44 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (R : TruthBridges T.val.val)
    (E : ErrorVocabulary T.val.val R) (X : ErrorBridges T.val.val E)
    (V : KnowledgeRoutes T.val.val) (K : KnowledgeKindBridges T.val.val V R E)
    (Q : NecessityViewBridges T.val.val V)
    (h x : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hx : S.val.val.Exists x) (i : S.val.val.Idea) (ri : S.val.val.ideatum i = .existence x)
    (reason : IsKind T.val.val V h i .second) : Q.perceivesAsNecessary h i := by
  have t := (II41 S T H B P R E X V K h hum actual i).2 (.inl reason)
  obtain ⟨_,_,invariant⟩ := EthicaPartI.Extended.I29 S
  exact Q.b44AgreementWithInvariantOrderIsRecognizedAsNecessary h i x reason ri
    (EthicaPartI.Core.A6 S.val i t) (fun w v hw hv ord => (invariant x hx w v hw hv ord).1)

theorem II45 (Q : EssenceInvolvementBridges T.val.val)
    (i : S.val.val.Idea) (x : S.val.val.Thing) (finite : S.val.val.FiniteDeterminate x)
    (ri : S.val.val.ideatum i = .existence x) :
    ∃ g a, S.val.val.God g ∧ S.val.val.AttributeOf a g ∧ Q.involvesAttributeConcept i a ∧
      Q.involvesEternalInfiniteDivineEssence i g := by
  obtain ⟨g,hg,_,all,_⟩ := EthicaPartI.Extended.I15 S
  obtain ⟨a,ga,xa,mode,essence⟩ :=
    Q.b45ActualModeHasAttributedEssenceIdea g x i hg finite ri (all x finite.1).1
  have underAttr := (II06 S T g x a hg finite.1 mode ga xa).1
  have diff : x ≠ g :=
    fun eq => EthicaPartI.Extended.ModeCannotBeSubstance S x mode (eq.symm ▸ hg.1)
  have cause := EthicaPartI.Extended.I16c1 S g hg x
    (S.property.b18ActualEffectInIntellectScope g x hg finite.1 diff)
  have attr := Q.b45KnowledgeOfEffectUnderAttributeInvolvesAttribute g x a i ri essence underAttr
    (EthicaPartI.Core.A4 S.val g (.existence x) cause).1
  exact ⟨g,a,hg,ga,attr,Q.b45AttributeConveysDivineEssence g a i hg ga
    ((EthicaPartI.Extended.I19 S g hg).2 a ga) attr⟩
end Extended

theorem trueAndAccessDoNotForceKnowingThatItIsTrue :
    ∃ trueIdea accessible certain : Bool → Prop, trueIdea false ∧ accessible false ∧ ¬ certain false :=
  ⟨fun i => i = false,fun i => i = false,fun i => i = true,rfl,rfl,Bool.noConfusion⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II43
#print axioms EthicaPartII.Extended.II44
#print axioms EthicaPartII.Extended.II45
