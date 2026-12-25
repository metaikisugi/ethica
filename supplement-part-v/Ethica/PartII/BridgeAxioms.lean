import Ethica.PartII.Core

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M)

structure BridgeAxioms : Prop where
  b01ThinkingHasAModalWitness :
    ∀ h, M.Exists h → N.human h → N.thinks h →
      ∃ x, M.Exists x ∧ M.Mode x ∧ N.particularThought x
  b01DifferentThoughtsShareAttribute :
    ∀ a x, N.particularThought x → M.ofAttribute x a →
      M.thoughtAttribute a ∧ (∀ y, N.particularThought y → M.ofAttribute y a)
  b02SensedBodyHasAModalWitness :
    ∀ h x a, N.sensedAffection h x a →
      M.Exists x ∧ M.Mode x ∧ N.particularExtension x
  b02DifferentExtendedModesShareAttribute :
    ∀ a x, N.particularExtension x → M.ofAttribute x a →
      N.extendsAttribute a ∧ (∀ y, N.particularExtension y → M.ofAttribute y a)
  b03ThoughtAndNatureConsequencesYieldComprehensiveCandidate :
    ∀ g a, M.God g → M.AttributeOf a g → M.thoughtAttribute a →
      (∀ x, M.inIntellectScope x → M.followsFromNature g x) →
      ∃ i, N.comprehensiveIdeaOf i g ∧ M.conceivedInPowerOf (N.ideaMode i) g ∧ M.Mode (N.ideaMode i)

  b04ComprehensiveIdeaInActualIntellect :
    ∀ g i, N.comprehensiveIdeaOf i g → ∃ m, M.actualIntellect m ∧ M.ideaInIntellect i m
  b04ComprehensiveScopeIsFixed :
    ∀ g i a, M.God g → N.comprehensiveIdeaOf i g → M.AttributeOf a g →
      M.ideaUnderAttribute i a →
      (M.TargetBearer (M.ideatum i) = g ∨
        M.isAffectionOf (M.TargetBearer (M.ideatum i)) g ∧ M.ofAttribute (M.TargetBearer (M.ideatum i)) a) →
      ∀ y, N.comprehensiveContent i y ↔ (y = g ∨ M.inIntellectScope y ∧ M.followsFromNature g y)
  b04SameComprehensiveContentSeparatesIdeaTokens :
    ∀ g i j, M.God g → N.comprehensiveIdeaOf i g → N.comprehensiveIdeaOf j g →
      (∀ y, N.comprehensiveContent i y ↔ N.comprehensiveContent j y) → i = j
  b05ActualFormalIdeaIsAParticularThought :
    ∀ i, M.Exists (N.ideaMode i) →
      M.Mode (N.ideaMode i) ∧ N.particularThought (N.ideaMode i)
  b06AssignedAttributeCorrespondsToConcept :
    ∀ x a, M.ofAttribute x a → N.conceptInvolvesAttribute x a
  b06SelfConceivedAttributeExcludesOtherAttributeFromMode :
    ∀ x a, N.conceptInvolvesAttribute x a → M.AttributeSelfConceived a →
      ∀ b, b ≠ a → ¬ N.conceptInvolvesAttribute x b
  b06AttributedModeHasFormalCauseQuaAttribute :
    ∀ g a x, M.God g → M.AttributeOf a g → M.ofAttribute x a →
      M.causes g (.existence x) → N.formalCauseAsAttribute g a (.existence x)
  b06AttributedCauseControlsAttributeOfConcept :
    ∀ g a x, N.formalCauseAsAttribute g a (.existence x) → N.conceptInvolvesAttribute x a
  b07AlignedKnowledgeYieldsIdeaOrder :
    ∀ c t i j, M.ideatum i = .existence c → M.ideatum j = t →
      M.dependsForKnowledge t c → N.ideaConnection i j
  b07IdeaOrderReflectsCausation :
    ∀ c t i j, M.ideatum i = .existence c → M.ideatum j = t →
      N.ideaConnection i j → M.causes c t

/-- II.8 scope conditions: no declaration of mere formal containment
    as temporal actuality. Kept outside the already realized II.1–7
    bridge bundle until the expanded model is checked. -/
structure ContainmentBridges : Prop where
  b08FormalEssenceContainmentMatchesEssentialProduction :
    ∀ g x, M.God g →
      (M.causes g (.essence x) ↔ ∃ a, M.AttributeOf a g ∧ N.formalEssenceInAttribute x a)
  b08ObjectiveContainmentMatchesLinkedIdeas :
    ∀ g x root i, M.God g → N.comprehensiveIdeaOf root g →
      M.ideatum root = .existence g → M.ideatum i = .essence x →
      (N.objectiveIncludedIn i root ↔ N.ideaConnection root i)
  b08DurationRequiresFurtherRepresentationalContent :
    ∀ x i, M.Exists x → (∃ l r, N.Duration x l r) →
      M.ideatum i = .essence x → N.ideaRepresentsTemporalExistence i x

def ActualSingularIdea (i : M.Idea) : Prop :=
  ∃ x, M.ideatum i = .existence x ∧ M.FiniteDeterminate x

structure FiniteIdeaBridges : Prop where
  b09ActualSingularIdeaHasFiniteFormalMode :
    ∀ i, ActualSingularIdea i → M.FiniteDeterminate (N.ideaMode i)
  b09PriorFiniteThoughtStateHasIdeaBearer :
    ∀ (w : M.Case) (i : M.Idea) (o : M.Operation)
      (p : M.FiniteOperativeState w), ActualSingularIdea i →
      M.causes p.val.1 (.existence (N.ideaMode i)) → M.determinesThis p.val.1 (N.ideaMode i) o →
      ∃ j, ActualSingularIdea j ∧ N.ideaMode j = p.val.1

/-- Scoped extra links in the printed proof of II.9c, not consequences
    of having an idea in God without qualification. -/
structure ObjectOccurrenceBridges : Prop where
  b09cComprehensiveIdeaCoversFormallyOperatingOccurrence :
    ∀ g root x o j, M.God g → N.comprehensiveIdeaOf root g →
      M.Exists (N.ideaMode root) → M.ideatum j = .existence x →
      M.FiniteDeterminate x → N.objectOccurrence x o →
      ∃ i, N.occurrenceRepresentedBy i x o ∧
        ActualSingularIdea i ∧ M.DeterminateIn M.actualCase (N.ideaMode i) o
  b09cOccurrenceHasCausalTarget :
    ∀ x o i, N.occurrenceRepresentedBy i x o →
      ∃ y, M.ideatum i = .existence y ∧ M.causes x (.existence y)
  b09cCausalEdgeAndFormalPredecessorAlign :
    ∀ x o i j p, M.ideatum j = .existence x → N.occurrenceRepresentedBy i x o →
      N.objectOccurrence x o → N.ideaConnection j i →
      M.causes (N.ideaMode p) (.existence (N.ideaMode i)) →
      M.ideatum p = .existence x

/-- Intrinsic cases concern only the natures under comparison. A
    substantial essence cannot cease to imply existence in such a case.
    Human essence must have an actual representative for II.10c. -/
structure HumanEssenceBridges : Prop where
  b10SubstantialNecessitySurvivesIntrinsicRestriction :
    ∀ s, M.Substance s → M.SelfCause s →
      ∀ w, N.intrinsicCaseAdmissible w → N.intrinsicExists w s
  b10cActualHumanHasEssenceRepresentative :
    ∀ h, N.human h → M.Exists h →
      ∃ x, M.Exists x ∧ N.EssentialBySetting x h

/-- II.11: the missing converses / transports in the printed proof
    from II.A3, II.8c and I.21–22 are scoped to constitutive ideas. -/
structure MindConstitutionBridges : Prop where
  b11PriorIdeasConstituteActualMind :
    ∀ h s g a, N.human h → M.Exists h → N.thinks h →
      N.EssentialByDoubleDependence s h → M.God g →
      M.AttributeOf a g → M.expressesAttributeDeterminately s a →
      (∀ affect, N.affectionOfMind affect h →
        ∃ i, N.ideaHeldBy i h ∧ N.affectIdeatum affect (M.ideatum i)) →
      ∃ i, N.primaryIdeaFor i h ∧ M.Exists (N.ideaMode i)
  b11ActualPrimaryIdeaHasExistenceIdeatum :
    ∀ h i, N.primaryIdeaFor i h → M.Exists (N.ideaMode i) →
      ∃ x, M.ideatum i = .existence x ∧ M.Exists x
  b11NonsingularActualObjectNeedsAttributeRoute :
    ∀ h i x, N.human h → N.primaryIdeaFor i h →
      M.ideatum i = .existence x → M.Exists x → ¬ M.FiniteDeterminate x →
      ∃ g a, M.God g ∧ M.AttributeOf a g ∧
        (M.followsDirectFromAttribute a x ∨
          ∃ m, M.ofAttribute m a ∧ M.StableInfiniteEffect m ∧ M.followsUnderModification a m x)
  b11PrimaryStableInfiniteObjectSupportsIntrinsicHumanExistence :
    ∀ h i x, N.primaryIdeaFor i h → M.ideatum i = .existence x →
      M.StableInfiniteEffect x → ∀ w, N.intrinsicCaseAdmissible w → N.intrinsicExists w h

structure MindPartBridges : Prop where
  b11cPrimaryFiniteIdeaMakesMindPart :
    ∀ h i x, N.primaryIdeaFor i h → M.ideatum i = .existence x →
      M.FiniteDeterminate x → N.partOfInfiniteIntellect h
  b11cQuaMindSupportsPerception :
    ∀ h i, N.partOfInfiniteIntellect h →
      (N.divineIdeaQuaMind i h ↔ N.perceivesOccurrenceIdea h i)
  b12SameObjectPredecessorFixesMindQualification :
    ∀ h x o i j p, N.primaryIdeaFor j h → M.ideatum j = .existence x →
      N.occurrenceRepresentedBy i x o → N.ideaConnection j i →
      M.ideatum p = .existence x →
      M.causes (N.ideaMode p) (.existence (N.ideaMode i)) →
      N.divineIdeaQuaMind i h

/-- II.13: the epistemic attribution and the discriminating effect
    are assumptions about the body/mind relation, not effects of the
    equality operation on a single ideatum field. -/
structure MindBodyBridges : Prop where
  b13SensedBodySample :
    ∀ h, N.human h → M.Exists h →
      ∃ b aff j o, N.Body b ∧ M.FiniteDeterminate b ∧
        N.sensedAffection h b aff ∧ M.ideatum j = .existence b ∧ N.objectOccurrence b o ∧
        (∀ i, N.occurrenceRepresentedBy i b o → N.perceivesOccurrenceIdea h i)
  b13DifferentPrimaryObjectExcludesQuaMind :
    ∀ h x b o i j, N.primaryIdeaFor j h → M.ideatum j = .existence x →
      x ≠ b → N.occurrenceRepresentedBy i b o → ¬ N.divineIdeaQuaMind i h
  b13ActualPrimaryTargetIsDirect :
    ∀ h j x, N.primaryIdeaFor j h → M.ideatum j = .existence x →
      M.FiniteDeterminate x → N.directMindObject h x
  b13DirectObjectHasFiniteConstitutiveIdea :
    ∀ h x, N.directMindObject h x →
      ∃ i, N.primaryIdeaFor i h ∧ M.ideatum i = .existence x ∧ M.FiniteDeterminate x
  b13DistinctObjectHasPerceptuallyDisallowedEffect :
    ∀ h b x y, N.human h → N.Body b → N.directMindObject h b →
      N.directMindObject h x → x ≠ b → M.EffectFollowsFromNature x y →
      ∃ o, N.objectOccurrence x o ∧ M.FiniteDeterminate y ∧
         (∀ i, N.occurrenceRepresentedBy i x o → N.perceivesOccurrenceIdea h i →
           N.sensesOrPerceives h y) ∧ ¬ N.Body y ∧ ¬ N.particularThought y
  b13cPrimaryIdeaAndSensedBodyConstituteHuman :
    ∀ h b i aff, N.human h → N.sensedAffection h b aff → N.Body b →
      N.primaryIdeaFor i h → M.ideatum i = .existence b → N.humanComposedOf h b i

def ExtendedModel (S : EthicaPartI.ExtendedModel) :=
  { K : CoreModel S // BridgeAxioms K.val }

end EthicaPartII
