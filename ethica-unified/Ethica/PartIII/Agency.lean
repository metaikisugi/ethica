import Ethica.PartIII.Core
import Ethica.PartII.II15
import Ethica.I34ToI36

namespace EthicaPartIII
variable {M : EthicaPartI} (N : EthicaPartII.Vocabulary M) (A : Vocabulary N)

structure AgencyBridges : Type where
  causedThroughIdea : M.Thing → M.Idea → M.Thing → Prop
  adequateInMind : M.Thing → M.Idea → Prop
  additionalExplanatoryScope : M.Thing → M.Idea → Prop
  b01ActualPerceptHasFormalExistence :
    ∀ h i, N.perceivesOccurrenceIdea h i → M.Exists (N.ideaMode i)
  b01EffectOfIdeaModeIsSameMentalEffect :
    ∀ h i e, N.divineIdeaQuaMind i h → M.EffectFollowsFromNature (N.ideaMode i) e →
      causedThroughIdea h i e
  b01AdequateIdeaSufficesInMind :
    ∀ h i, N.divineIdeaQuaMind i h → N.AdequateIdea i → adequateInMind h i
  b01InadequateIdeaRequiresAdditionalScope :
    ∀ h i, N.divineIdeaQuaMind i h → ¬ N.AdequateIdea i → additionalExplanatoryScope h i
  b01SufficiencyTransfersToSameEffect :
    ∀ h i e, causedThroughIdea h i e → adequateInMind h i →
      M.EffectFollowsFromNature h e ∧ A.AdequateCause h e
  b01AdditionalScopeMakesCausePartial :
    ∀ h i e, causedThroughIdea h i e → additionalExplanatoryScope h i →
      (A.effectIn e h ∨ M.EffectFollowsFromNature h e) ∧ A.PartialCause h e

structure ProximateOriginBridges {V : EthicaPartII.BodyMotion N}
    (Q : EthicaPartII.HumanBodyVocabulary V) (C : EthicaPartII.IdeaCompositionBridges Q)
    (U : AgencyBridges N A) : Type where
  proximateMentalEffect : M.Thing → M.Thing → Prop
  b03ComposedPrimaryIdeaLocatesOrigin :
    ∀ h b j e, N.primaryIdeaFor j h → M.ideatum j = .existence b →
      EthicaPartII.AtLeast M.Idea Q.minDiversity (C.ideaProperPartOf · j) →
      proximateMentalEffect h e → ∃ i, N.perceivesOccurrenceIdea h i ∧ U.causedThroughIdea h i e

structure AttrDeterminationBridges : Type where
  bodyDeterminesThinking : M.Thing → M.Idea → Prop
  thinkingDeterminesBody : M.Idea → M.Thing → M.Operation → Prop
  b02AttributesDistinct : ∀ a b, M.thoughtAttribute a → N.extendsAttribute b → a ≠ b
  b02CrossEffectWouldUseBodyAttribute :
    ∀ g d a i, M.God g → N.Body d → M.AttributeOf a g → N.extendsAttribute a →
      M.ofAttribute d a → bodyDeterminesThinking d i →
      N.formalCauseAsAttribute g a (.existence (N.ideaMode i))
  b02ReverseEffectWouldUseThoughtAttribute :
    ∀ g d a i o, M.God g → M.thoughtAttribute a →
      N.formalCauseAsAttribute g a (.existence (N.ideaMode i)) → thinkingDeterminesBody i d o →
      N.formalCauseAsAttribute g a (.existence d)

namespace Extended
open EthicaPartII
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)
variable (A : Vocabulary T.val.val) (U : AgencyBridges T.val.val A)

theorem III01 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val)
    (h : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (i : S.val.val.Idea) (seen : T.val.val.perceivesOccurrenceIdea h i) :
    (∃ e, U.causedThroughIdea h i e) ∧
    ∀ e, U.causedThroughIdea h i e →
      (T.val.val.AdequateIdea i → A.Acts h e) ∧
      (¬ T.val.val.AdequateIdea i → A.Suffers h e) := by
  have qua := ((EthicaPartII.Extended.II11c S T H B P h hum actual).2 i).mpr seen
  obtain ⟨e,hf⟩ := EthicaPartI.Extended.I36 S (T.val.val.ideaMode i)
    (U.b01ActualPerceptHasFormalExistence h i seen)
  exact ⟨⟨e,U.b01EffectOfIdeaModeIsSameMentalEffect h i e qua hf⟩,fun x origin =>
    ⟨fun adequate => U.b01SufficiencyTransfersToSameEffect h i x origin
       (U.b01AdequateIdeaSufficesInMind h i qua adequate),
     fun incomplete => U.b01AdditionalScopeMakesCausePartial h i x origin
       (U.b01InadequateIdeaRequiresAdditionalScope h i qua incomplete)⟩⟩

theorem III02 (R : AttrDeterminationBridges T.val.val)
    (b : S.val.val.Thing) (i : S.val.val.Idea) (o : S.val.val.Operation)
    (body : T.val.val.Body b) (ab : S.val.val.Exists b) (ai : S.val.val.Exists (T.val.val.ideaMode i)) :
    ¬ R.bodyDeterminesThinking b i ∧ ¬ R.thinkingDeterminesBody i b o := by
  obtain ⟨mode,g,a,hg,ga,extension,ba,bexp⟩ := body
  obtain ⟨c,thought,ideaOrigin,onlyThought⟩ := EthicaPartII.Extended.II05 S T g i hg ai
  have ne := R.b02AttributesDistinct c a thought extension
  have onlyBody := (EthicaPartII.Extended.II06 S T g b a hg ab mode ga ba).2
  exact ⟨fun cross => onlyThought a (Ne.symm ne)
      (R.b02CrossEffectWouldUseBodyAttribute g b a i hg ⟨mode,g,a,hg,ga,extension,ba,bexp⟩ ga extension ba cross),
    fun cross => onlyBody c ne (R.b02ReverseEffectWouldUseThoughtAttribute g b c i o hg thought ideaOrigin cross)⟩

theorem III03 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (K : ContainmentBridges T.val.val) (W : BodyMotion T.val.val)
    (Q : HumanBodyVocabulary W) (L : SixBodyPostulates Q) (C : IdeaCompositionBridges Q)
    (Z : ProximateOriginBridges T.val.val A Q C U)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∀ e, Z.proximateMentalEffect h e →
      (A.Acts h e → ∃ i, T.val.val.perceivesOccurrenceIdea h i ∧ U.causedThroughIdea h i e ∧ T.val.val.AdequateIdea i) ∧
      (A.Suffers h e → ∃ i, T.val.val.perceivesOccurrenceIdea h i ∧ U.causedThroughIdea h i e ∧ ¬ T.val.val.AdequateIdea i) := by
  obtain ⟨b,j,_,primary,rep,parts⟩ := EthicaPartII.Extended.II15 S T H B P F O D K W Q L C h g hum actual hg
  intro e prox
  obtain ⟨i,seen,origin⟩ := Z.b03ComposedPrimaryIdeaLocatesOrigin h b j e primary rep parts prox
  obtain ⟨act,pass⟩ := (III01 S T A U H B P h hum actual i seen).2 e origin
  exact ⟨fun does => ⟨i,seen,origin,Classical.byContradiction (fun bad =>
      A.actionAndPassionCannotBeSameEffectInSameScope h e does (pass bad))⟩,
     fun suffers => ⟨i,seen,origin,fun good =>
      A.actionAndPassionCannotBeSameEffectInSameScope h e (act good) suffers⟩⟩

end Extended

/-- A proof about the frequency of ideas does not count effects unless
    different ideas can be matched to different effects. -/
theorem twoIdeaOriginsNeedNotGiveTwoEffects :
    ∃ origin : Bool → Unit → Prop, (∀ i, ∃ e, origin i e) ∧
      ¬ ∃ a b : Unit, a ≠ b :=
  ⟨fun _ _ => True,fun _ => ⟨(),trivial⟩,fun ⟨a,b,ne⟩ => ne (Subsingleton.elim a b)⟩

end EthicaPartIII
#print axioms EthicaPartIII.Extended.III01
#print axioms EthicaPartIII.Extended.III02
#print axioms EthicaPartIII.Extended.III03
