import Ethica.Closed.FormalAndAdequateCauseAudit

namespace EthicaPartII.KnowledgeRoutes
variable {M : EthicaPartI} {N : Vocabulary M}
variable (V : KnowledgeRoutes N)

/-- Keep the registered rational routes, without a claim that
any of them also reaches its result by the third kind. -/
def withoutThird : KnowledgeRoutes N :=
  { V with proceedsFromAdequateAttributeEssence := fun _ _ => False }

theorem reasonOrIntuitionUnchangedWhenReasonAlreadyCovers
    (cover : ∀ h i, IsKind N V h i .third → IsKind N V h i .second)
    (h : M.Thing) (i : M.Idea) :
    (IsKind N V.withoutThird h i .second ∨ IsKind N V.withoutThird h i .third) ↔
    (IsKind N V h i .second ∨ IsKind N V h i .third) := by
  exact ⟨fun p => p.elim Or.inl False.elim,
    fun p => p.elim Or.inl (fun t => .inl (cover h i t))⟩

/-- The II.41–42 bridge laws use reason or intuition as a disjunction.
Where the third-kind outputs already have rational routes, none of
those laws forces their classification under the third kind. -/
theorem withoutThirdPreservesKnowledgeKindBridges
    {R : TruthBridges N} {E : ErrorVocabulary N R}
    (K : KnowledgeKindBridges N V R E)
    (cover : ∀ h i, IsKind N V h i .third → IsKind N V h i .second) :
    KnowledgeKindBridges N V.withoutThird R E where
  b41IncompleteFalseJudgmentArisesFromFirstOrigin := K.b41IncompleteFalseJudgmentArisesFromFirstOrigin
  b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea h i well :=
    K.b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea h i
      ((V.reasonOrIntuitionUnchangedWhenReasonAlreadyCovers cover h i).mp well)
  b42DiscriminationRequiresAdequateAssessment := K.b42DiscriminationRequiresAdequateAssessment
  b42AdequateDiscriminationExhaustsRationalAndIntuitiveRoutes h i judges adequate :=
    (V.reasonOrIntuitionUnchangedWhenReasonAlreadyCovers cover h i).mpr
      (K.b42AdequateDiscriminationExhaustsRationalAndIntuitiveRoutes h i judges adequate)
  b42NoFirstOriginAloneSuffices h i first no :=
    K.b42NoFirstOriginAloneSuffices h i first
      (fun old => no ((V.reasonOrIntuitionUnchangedWhenReasonAlreadyCovers cover h i).mpr old))
end EthicaPartII.KnowledgeRoutes
