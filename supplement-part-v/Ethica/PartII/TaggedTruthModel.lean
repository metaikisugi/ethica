import Ethica.PartII.TaggedDurationModel
import Ethica.PartII.II43ToII45

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def taggedTruth : TruthBridges taggedEpisode where
  referredToGodAsComplete _ := True
  adequacyInMind i h := taggedEpisode.perceivesOccurrenceIdea h i ∧ taggedEpisode.AdequateIdea i
  positiveFormOfError x i := taggedBase.Exists x ∧ ¬ taggedBase.agreesWith i (taggedBase.ideatum i)
  b32DivineIdeaHasScopedCausalMatch := fun _ _ =>
    ⟨(0 : Nat),(Sum.inl 0 : IdeaCoordinate),rfl,.inl rfl⟩
  b32DivineMatchedOrderYieldsAgreement := fun _ _ _ _ _ _ => trivial
  b32AgreementIsSufficientForTruthOnDivineScope := fun _ _ _ => trivial
  b33PositiveErrorWouldHaveActualMode := fun _ _ h => h.1
  b33AdmitPositiveCandidateToCompleteGodScope := fun _ _ _ _ _ _ _ => trivial
  b33ErrorFormDisagreesWithItsObject := fun _ _ h => h.2
  b34AdequateQuaMindBelongsToCompleteScope := fun _ _ _ _ _ => trivial

def taggedError : ErrorVocabulary taggedEpisode taggedTruth where
  judgmentFalseIn i h := i = (Sum.inl 3 : IdeaCoordinate) ∧ h = (3 : Nat)
  totalIgnoranceIn _ _ := False
  requiredCorrectiveIdea i k := i = (Sum.inl 3 : IdeaCoordinate) ∧ k = (Sum.inl 99 : IdeaCoordinate)
  particularMindView i h := i = (Sum.inl 3 : IdeaCoordinate) ∧ h = (3 : Nat)
  judgmentUsesCompleteScope i _ := i = (Sum.inr 4 : IdeaCoordinate)

theorem taggedErrorBridges : ErrorBridges taggedEpisode taggedError where
  b35FalsityPartition := by
    intro i h bad
    refine .inr (.inr ⟨⟨.inl bad.1,bad.2⟩,(Sum.inl 99 : IdeaCoordinate),⟨bad.1,rfl⟩,?_⟩)
    intro seen
    rcases seen.1 with e | e | e
    · exact (by decide : (99 : Nat) ≠ 3) (Sum.inl.inj e)
    · exact (by decide : (99 : Nat) ≠ 13) (Sum.inl.inj e)
    · exact Sum.noConfusion e
  b35FalseJudgmentNotPureIgnorance := fun _ _ _ h => h
  b36CompleteJudgmentUsesDivineIdea := fun _ _ _ => trivial
  b36TrueIdeaInCompleteJudgmentExcludesFalsity :=
    fun _ _ scope _ bad => Sum.noConfusion (scope.symm.trans bad.1)
  b36NonDivineFalseJudgmentUsesParticularScope := fun _ _ p _ => p

/-- Error is in an incomplete judgement, not a positive mode which
    would be intrinsically opposed to the whole causal order. -/
theorem completeIdeaAndIncompleteJudgmentCoexist :
    taggedBase.isTrueIdea (Sum.inl 3 : IdeaCoordinate) ∧
    taggedError.judgmentFalseIn (Sum.inl 3 : IdeaCoordinate) (3 : Nat) ∧
    IncompleteJudgment taggedEpisode taggedError (Sum.inl 3 : IdeaCoordinate) (3 : Nat) ∧
    taggedError.particularMindView (Sum.inl 3 : IdeaCoordinate) (3 : Nat) := by
  have bad : taggedError.judgmentFalseIn (Sum.inl 3 : IdeaCoordinate) (3 : Nat) := ⟨rfl,rfl⟩
  have causal := Extended.II36 taggedExtended taggedII taggedTruth taggedError taggedErrorBridges
    (Sum.inl 3 : IdeaCoordinate) (3 : Nat) trivial false true trivial trivial trivial
  exact ⟨Extended.II32 taggedExtended taggedII taggedTruth _ trivial,bad,
    Extended.II35 taggedExtended taggedII taggedTruth taggedError taggedErrorBridges _ _ bad,causal.2.2.2 bad⟩

def taggedKnowledge : KnowledgeRoutes taggedEpisode where
  learnedFromFragmentarySensation h i := h = (3 : Nat) ∧ i = (Sum.inl 3 : IdeaCoordinate)
  learnedFromSigns _ _ := False
  learnedFromCommonNotions h i := h = (3 : Nat) ∧ i = (Sum.inr 4 : IdeaCoordinate)
  proceedsFromAdequateAttributeEssence _ _ := False
  distinguishesBy h i := h = (3 : Nat) ∧ i = (Sum.inr 4 : IdeaCoordinate)

theorem taggedKnowledgeBridges : KnowledgeKindBridges taggedEpisode taggedKnowledge taggedTruth taggedError where
  b41IncompleteFalseJudgmentArisesFromFirstOrigin := fun _ _ bad _ => .inl ⟨bad.2,bad.1⟩
  b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea := by
    intro h i source
    have reason := source.resolve_right id
    have access : taggedEpisode.perceivesOccurrenceIdea h i := ⟨.inr (.inr reason.2),reason.1⟩
    have adequate : taggedEpisode.AdequateIdea i :=
      fun _ _ => .inl (fun e => Sum.noConfusion (reason.2.symm.trans e))
    exact ⟨access,adequate,access,adequate⟩
  b42DiscriminationRequiresAdequateAssessment := fun _ _ h _ _ =>
    .inl (fun e => Sum.noConfusion (h.2.symm.trans e))
  b42AdequateDiscriminationExhaustsRationalAndIntuitiveRoutes := fun _ _ h _ => .inl h
  b42NoFirstOriginAloneSuffices := by
    intro h i first _ adequate
    have firstForm := first.resolve_right id
    exact (adequate (Sum.inr 99 : IdeaCoordinate) trivial).elim (fun p => p firstForm.2) (fun p => p rfl)

theorem thisErrorIsFirstKindAndTheCommonNotionIsTrue :
    IsKind taggedEpisode taggedKnowledge (3 : Nat) (Sum.inl 3 : IdeaCoordinate) .first ∧
    taggedBase.isTrueIdea (Sum.inr 4 : IdeaCoordinate) ∧
    ¬ taggedKnowledge.distinguishesBy (3 : Nat) (Sum.inl 3 : IdeaCoordinate) := by
  have route := Extended.II41 taggedExtended taggedII taggedHumanEssence taggedMindConstitution
    taggedMindPart taggedTruth taggedError taggedErrorBridges taggedKnowledge taggedKnowledgeBridges
    (3 : Nat) rfl trivial
  have origins := (route (Sum.inl 3 : IdeaCoordinate)).1 completeIdeaAndIncompleteJudgmentCoexist.2.1
  have truth := (route (Sum.inr 4 : IdeaCoordinate)).2 (.inl ⟨rfl,rfl⟩)
  have exclusion := (II42 taggedEpisode taggedKnowledge taggedKnowledgeBridges
    (3 : Nat) (Sum.inl 3 : IdeaCoordinate)).2
  exact ⟨origins,truth,exclusion origins (fun k => k.elim (fun k => Sum.noConfusion k.2) id)⟩

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.completeIdeaAndIncompleteJudgmentCoexist
#print axioms EthicaPartII.Audit.thisErrorIsFirstKindAndTheCommonNotionIsTrue
