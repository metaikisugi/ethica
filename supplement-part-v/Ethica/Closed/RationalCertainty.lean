import Ethica.Closed.CommonUnderstanding
import Ethica.PartII.II43ToII45

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : EthicaClosed.ThroughIIConstitution)

theorem II41 (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (V : KnowledgeRoutes F.N) (K : KnowledgeKindBridges F.N V R E)
    (h : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) :
    ∀ i, (E.judgmentFalseIn i h → IsKind F.N V h i .first) ∧
      ((IsKind F.N V h i .second ∨ IsKind F.N V h i .third) → F.M.isTrueIdea i) := by
  intro i
  constructor
  · intro bad
    exact K.b41IncompleteFalseJudgmentArisesFromFirstOrigin h i bad (F.II35 R E X i h bad).2
  · intro reasoned
    obtain ⟨seen,adequate,here⟩ := K.b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea h i reasoned
    exact F.II34 R h i human actual seen adequate here

/-- This is the necessary route claim, not a decision method for
correctly classifying arbitrary propositions. Nor does first-kind
material falsify an independent second-kind derivation. -/
theorem II42 (R : TruthBridges F.N) (E : ErrorVocabulary F.N R)
    (V : KnowledgeRoutes F.N) (K : KnowledgeKindBridges F.N V R E) (h : F.M.Thing) (i : F.M.Idea) :
    (V.distinguishesBy h i → F.N.AdequateIdea i ∧
      (IsKind F.N V h i .second ∨ IsKind F.N V h i .third)) ∧
    (IsKind F.N V h i .first →
      ¬ (IsKind F.N V h i .second ∨ IsKind F.N V h i .third) → ¬ V.distinguishesBy h i) := by
  have first : V.distinguishesBy h i → F.N.AdequateIdea i ∧
      (IsKind F.N V h i .second ∨ IsKind F.N V h i .third) := fun hp =>
    ⟨K.b42DiscriminationRequiresAdequateAssessment h i hp,
      K.b42AdequateDiscriminationExhaustsRationalAndIntuitiveRoutes h i hp
        (K.b42DiscriminationRequiresAdequateAssessment h i hp)⟩
  exact ⟨first,fun _ none discriminates => none (first discriminates).2⟩

structure ReflectedCertaintyLaws (R : TruthBridges F.N) where
  certainOf : F.M.Thing → F.M.Idea → Prop
  hasTruthInThisPerspective : F.M.Thing → F.M.Idea → Prop
  trueInUsIsAdequate :
    ∀ h i, F.N.perceivesOccurrenceIdea h i → F.M.isTrueIdea i → hasTruthInThisPerspective h i →
      F.N.AdequateIdea i ∧ R.adequacyInMind i h
  accessibleTrueReflectionGivesCertainty :
    ∀ h i k, F.M.ideatum k = .existence (F.N.ideaMode i) →
      F.N.perceivesOccurrenceIdea h k → F.N.AdequateIdea k → F.M.isTrueIdea k → certainOf h i
  appropriateReflectionSharesScopeAndAdequacy :
    ∀ h i k, F.N.divineIdeaQuaMind i h → F.N.AdequateIdea i → R.adequacyInMind i h →
      F.M.ideatum k = .existence (F.N.ideaMode i) → F.M.FiniteDeterminate (F.N.ideaMode k) →
      F.N.divineIdeaQuaMind k h ∧ F.N.AdequateIdea k ∧ R.adequacyInMind k h

/-- The reflected token is constructed from the actual finite
first-order mode. Its access and adequacy qua this mind remain
assumptions about reflection, not consequences of existence. -/
theorem II43 (R : TruthBridges F.N) (C : ReflectedCertaintyLaws F R)
    (h g : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (finite : F.M.FiniteDeterminate (F.N.ideaMode i)) (seen : F.N.perceivesOccurrenceIdea h i)
    (truth : F.M.isTrueIdea i) (here : C.hasTruthInThisPerspective h i) :
    C.certainOf h i ∧ ∃ k, F.M.ideatum k = .existence (F.N.ideaMode i) ∧
      F.M.InGod g (F.N.ideaMode k) ∧ F.N.perceivesOccurrenceIdea h k ∧
      F.N.AdequateIdea k ∧ F.M.isTrueIdea k := by
  have samePerspective := (Extended.II11c F.toThroughII.I F.toThroughII.II
    F.humanOrigin F.constitution F.partInIntellect h human actual).2
  obtain ⟨ad,full⟩ := C.trueInUsIsAdequate h i seen truth here
  obtain ⟨k,rk,fk,inGod⟩ := F.reflectionOfActualFiniteMode g hg i finite
  obtain ⟨qua,ak,adequateHere⟩ := C.appropriateReflectionSharesScopeAndAdequacy h i k
    ((samePerspective i).mpr seen) ad full rk fk
  have seeK := (samePerspective k).mp qua
  have t := F.II34 R h k human actual seeK ak adequateHere
  exact ⟨C.accessibleTrueReflectionGivesCertainty h i k rk seeK ak t,k,rk,inGod,seeK,ak,t⟩

theorem II44 (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (V : KnowledgeRoutes F.N) (K : KnowledgeKindBridges F.N V R E)
    (Q : NecessityViewBridges F.N V) (h x : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (hx : F.M.Exists x)
    (ri : F.M.ideatum i = .existence x) (reason : IsKind F.N V h i .second) :
    F.M.isTrueIdea i ∧ F.M.agreesWith i (.existence x) ∧ Q.perceivesAsNecessary h i := by
  have truth := ((F.II41 R E X V K h human actual i).2 (.inl reason))
  have agrees := EthicaPartI.Core.A6 F.toThroughII.I.val i truth
  obtain ⟨_,_,invariant⟩ := EthicaPartI.Extended.I29 F.toThroughII.I
  exact ⟨truth,ri ▸ agrees,Q.b44AgreementWithInvariantOrderIsRecognizedAsNecessary h i x reason ri agrees
    (fun w v hw hv same => (invariant x hx w v hw hv same).1)⟩

structure TemporalContingencyLaws (V : KnowledgeRoutes F.N) (Q : NecessityViewBridges F.N V) where
  waversAbout : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Time → Prop
  imaginesAlternative : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Time → Prop
  temporalWaveringHasReasonOrImaginarySource :
    ∀ h x i t, waversAbout h x i t → IsKind F.N V h i .second ∨ imaginesAlternative h x i t
  necessaryContemplationExcludesWaveringInSameRespect :
    ∀ h x i t, F.M.ideatum i = .existence x → Q.perceivesAsNecessary h i → ¬ waversAbout h x i t

/-- II.44c1: wavering about a dated presence is a mental
alternative, not a physical alternative under the same complete
causal order. The source partition is a disclosed hypothesis. -/
theorem II44c1 (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (V : KnowledgeRoutes F.N) (K : KnowledgeKindBridges F.N V R E)
    (Q : NecessityViewBridges F.N V) (A : TemporalContingencyLaws F V Q)
    (h x : F.M.Thing) (i : F.M.Idea) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hx : F.M.Exists x)
    (ri : F.M.ideatum i = .existence x) (wavers : A.waversAbout h x i t) :
    A.imaginesAlternative h x i t := by
  apply (A.temporalWaveringHasReasonOrImaginarySource h x i t wavers).resolve_left
  intro reason
  exact A.necessaryContemplationExcludesWaveringInSameRespect h x i t ri
    (F.II44 R E X V K Q h x i human actual hx ri reason).2.2 wavers

structure AtemporalReasonLaws (V : KnowledgeRoutes F.N) (Q : NecessityViewBridges F.N V) where
  underAspect : F.M.Thing → F.M.Thing → F.M.Idea → Prop
  necessityOfCausalOrderCountsAsEternalAspect :
    ∀ g h x i, F.M.God g → IsKind F.N V h i .second →
      F.M.ideatum i = .existence x → Q.perceivesAsNecessary h i →
      F.M.followsFromNature g x → F.M.dependsForKnowledge (.existence x) g →
      underAspect h x i

/-- First printed route of II.44c2: read the necessity under
God's nature. The second route via common notions and their
conceptual independence is not asserted by this lemma. -/
theorem II44c2 (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (V : KnowledgeRoutes F.N) (K : KnowledgeKindBridges F.N V R E)
    (Q : NecessityViewBridges F.N V) (A : AtemporalReasonLaws F V Q)
    (g h x : F.M.Thing) (i : F.M.Idea) (hg : F.M.God g)
    (human : F.N.human h) (actual : F.M.Exists h) (hx : F.M.Exists x)
    (different : x ≠ g) (ri : F.M.ideatum i = .existence x)
    (reason : IsKind F.N V h i .second) :
    F.M.isTrueIdea i ∧ A.underAspect h x i := by
  obtain ⟨truth,_,necessary⟩ := F.II44 R E X V K Q h x i human actual hx ri reason
  have scope := F.toThroughII.I.property.b18ActualEffectInIntellectScope g x hg hx different
  have nature := (EthicaPartI.Extended.I16 F.toThroughII.I g hg).1 x scope
  have cause := EthicaPartI.Extended.I16c1 F.toThroughII.I g hg x scope
  exact ⟨truth,A.necessityOfCausalOrderCountsAsEternalAspect g h x i hg reason ri necessary nature
    (EthicaPartI.Core.A4 F.toThroughII.I.val g (.existence x) cause).1⟩

/-- The second printed route from commonity to the absence of
temporal reference is separate from following from God's nature. -/
structure AtemporalCommonLaws (B : AffectionLayer F) (C : CommonKnowledgeLayer F B) where
  conceivedWithoutTime : F.M.Thing → F.M.Idea → Prop
  understoodUnderAspect : F.M.Thing → F.M.Thing → F.M.Idea → Prop
  nonessentialCommonFeatureDoesNotDependOnDatedBearer :
    ∀ h a i, C.asCommon h a i → CommonInFamily F.N C.common F.N.Body a →
      (∀ x, F.N.Body x → ¬ F.N.EssentialByDoubleDependence a x) →
      F.N.AdequateIdea i → conceivedWithoutTime h i
  timelessCommonConceptionIsUnderAspect :
    ∀ h a i, C.asCommon h a i → conceivedWithoutTime h i → understoodUnderAspect h a i

theorem II44c2CommonRoute (B : AffectionLayer F) (C : CommonKnowledgeLayer F B)
    (U : AtemporalCommonLaws F B C) (g h a : F.M.Thing) (i : F.M.Idea)
    (hg : F.M.God g) (human : F.N.human h) (actual : F.M.Exists h)
    (common : CommonInFamily F.N C.common F.N.Body a)
    (separable : ∀ x, F.N.Body x → ConceptCanBeSeparatedInsideFamily F.N F.N.Body x)
    (access : ∀ b, F.N.Body b → F.N.directMindObject h b →
      ∃ e o, F.N.Body e ∧ B.motion.jointlyDeterminesEffect b e o ∧ C.recognition.actsThroughFeature b e o a)
    (isCommonIdea : C.asCommon h a i) (seen : F.N.perceivesOccurrenceIdea h i) :
    F.N.AdequateIdea i ∧ U.conceivedWithoutTime h i ∧ U.understoodUnderAspect h a i := by
  have ad := F.II38ForAnyCommonFeature B C a h g human actual hg common access i isCommonIdea seen
  have nonessential := F.II37 B C F.N.Body a common separable
  have timeless := U.nonessentialCommonFeatureDoesNotDependOnDatedBearer h a i isCommonIdea common nonessential ad
  exact ⟨ad,timeless,U.timelessCommonConceptionIsUnderAspect h a i isCommonIdea timeless⟩

/-- The same God and the same attribute are kept throughout the
derivation. Knowing an actual finite thing under an attribute does
not thereby adequately know that individual in all respects. -/
theorem II45 (Q : EssenceInvolvementBridges F.N) (g x : F.M.Thing) (i : F.M.Idea)
    (hg : F.M.God g) (finite : F.M.FiniteDeterminate x) (ri : F.M.ideatum i = .existence x) :
    ∃ a, F.M.AttributeOf a g ∧ F.M.ofAttribute x a ∧
      F.N.formalCauseAsAttribute g a (.existence x) ∧
      Q.involvesAttributeConcept i a ∧ Q.involvesEternalInfiniteDivineEssence i g := by
  let I := F.toThroughII.I
  let T := F.toThroughII.II
  obtain ⟨d,hd,actualD,situated,_⟩ := EthicaPartI.Extended.I15 I
  have ac := I.property.b13ActualCaseAdmissible
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 I
  have actualG := EthicaPartI.Extended.I11GivenCandidate I g hg _ ac
  have same := (unique d (actualD _ ac) hd.1).trans (unique g actualG hg.1).symm
  have inGod : F.M.InGod g x := same ▸ (situated x finite.1).1
  obtain ⟨a,ga,xa,mode,essence⟩ := Q.b45ActualModeHasAttributedEssenceIdea g x i hg finite ri inGod
  have formal := (Extended.II06 I T g x a hg finite.1 mode ga xa).1
  have diff : x ≠ g := fun eq => EthicaPartI.Extended.ModeCannotBeSubstance I x mode (eq.symm ▸ hg.1)
  have cause := EthicaPartI.Extended.I16c1 I g hg x
    (I.property.b18ActualEffectInIntellectScope g x hg finite.1 diff)
  have concept := Q.b45KnowledgeOfEffectUnderAttributeInvolvesAttribute g x a i ri essence formal
    (EthicaPartI.Core.A4 I.val g (.existence x) cause).1
  exact ⟨a,ga,xa,formal,concept,Q.b45AttributeConveysDivineEssence g a i hg ga
    ((EthicaPartI.Extended.I19 I g hg).2 a ga) concept⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.II41
#print axioms EthicaClosed.ThroughIIConstitution.II42
#print axioms EthicaClosed.ThroughIIConstitution.II43
#print axioms EthicaClosed.ThroughIIConstitution.II44
#print axioms EthicaClosed.ThroughIIConstitution.II44c2
#print axioms EthicaClosed.ThroughIIConstitution.II44c1
#print axioms EthicaClosed.ThroughIIConstitution.II45
#print axioms EthicaClosed.ThroughIIConstitution.II44c2CommonRoute
