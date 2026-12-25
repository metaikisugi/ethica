import Ethica.Closed.AwarenessAndChoice

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII EthicaPartIII
variable (F : EthicaClosed.ThroughIIConstitution)

structure OptionRepresentation where
  realizes : F.M.Thing → F.M.Operation → F.M.Thing → F.M.Idea → TimeReference → Prop

structure ComparisonAcrossTime (D : FeasibleChoiceOrder F.M) (O : OptionRepresentation F)
    (R : TruthBridges F.N) (C : ReflectedCertaintyLaws F R)
    (V : KnowledgeRoutes F.N) (Q : NecessityViewBridges F.N V)
    (L : AtemporalReasonLaws F V Q) where
  matchedOptionTransfersFirstPosition :
    ∀ h x p q i j, O.realizes h p x i .future → O.realizes h p x j .present →
      RationalTimeProfile F R C V Q L h x i → RationalTimeProfile F R C V Q L h x j →
      (∀ m, F.N.genuineIntrinsicIdeaMark m →
        (F.N.hasIntrinsicIdeaMark i m ↔ F.N.hasIntrinsicIdeaMark j m)) →
      D.better h p .present q .present → D.better h p .future q .present
  matchedOptionTransfersSecondPosition :
    ∀ h x p q i j, O.realizes h p x i .future → O.realizes h p x j .present →
      RationalTimeProfile F R C V Q L h x i → RationalTimeProfile F R C V Q L h x j →
      (∀ m, F.N.genuineIntrinsicIdeaMark m →
        (F.N.hasIntrinsicIdeaMark i m ↔ F.N.hasIntrinsicIdeaMark j m)) →
      D.better h q .present p .present → D.better h q .present p .future

/-- Take the already-checked rational profiles as input and
isolate the two transfers of comparison, in opposite positions. -/
theorem IV66MatchedOptionComparison
    (D : FeasibleChoiceOrder F.M) (O : OptionRepresentation F)
    (R : TruthBridges F.N) (C : ReflectedCertaintyLaws F R)
    (V : KnowledgeRoutes F.N) (Q : NecessityViewBridges F.N V)
    (L : AtemporalReasonLaws F V Q) (H : ComparisonAcrossTime F D O R C V Q L)
    (h x : F.M.Thing) (p q : F.M.Operation) (i j : F.M.Idea)
    (futureP : O.realizes h p x i .future) (presentP : O.realizes h p x j .present)
    (pFuture : RationalTimeProfile F R C V Q L h x i)
    (pPresent : RationalTimeProfile F R C V Q L h x j)
    (marks : ∀ m, F.N.genuineIntrinsicIdeaMark m →
      (F.N.hasIntrinsicIdeaMark i m ↔ F.N.hasIntrinsicIdeaMark j m))
    (pFeasible : D.available h p .future) (qFeasible : D.available h q .present) :
    (D.better h p .present q .present → D.rationallyPrefers h p .future q .present) ∧
    (D.better h q .present p .present → D.rationallyPrefers h q .present p .future) := by
  exact ⟨fun betterGood => D.IV65 h p q .future .present pFeasible qFeasible
      (H.matchedOptionTransfersFirstPosition h x p q i j futureP presentP pFuture pPresent marks betterGood),
    fun smallerEvil => D.IV65 h q p .present .future qFeasible pFeasible
      (H.matchedOptionTransfersSecondPosition h x p q i j futureP presentP pFuture pPresent marks smallerEvil)⟩

theorem IV66 (D : FeasibleChoiceOrder F.M) (O : OptionRepresentation F)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (V : KnowledgeRoutes F.N) (K : KnowledgeKindBridges F.N V R E)
    (Q : NecessityViewBridges F.N V) (L : AtemporalReasonLaws F V Q)
    (C : ReflectedCertaintyLaws F R) (J : TemporalLabels F)
    (H : ComparisonAcrossTime F D O R C V Q L)
    (g h x : F.M.Thing) (p q : F.M.Operation) (i j : F.M.Idea)
    (hg : F.M.God g) (human : F.N.human h) (actual : F.M.Exists h)
    (hx : F.M.Exists x) (different : x ≠ g)
    (dateI : J.assigned h i .future) (dateJ : J.assigned h j .present)
    (ri : F.M.ideatum i = .existence x) (rj : F.M.ideatum j = .existence x)
    (reasonI : IsKind F.N V h i .second) (reasonJ : IsKind F.N V h j .second)
    (fi : F.M.FiniteDeterminate (F.N.ideaMode i)) (fj : F.M.FiniteDeterminate (F.N.ideaMode j))
    (hi : C.hasTruthInThisPerspective h i) (hj : C.hasTruthInThisPerspective h j)
    (futureP : O.realizes h p x i .future) (presentP : O.realizes h p x j .present)
    (pFeasible : D.available h p .future) (qFeasible : D.available h q .present) :
    (D.better h p .present q .present → D.rationallyPrefers h p .future q .present) ∧
    (D.better h q .present p .present → D.rationallyPrefers h q .present p .future) := by
  obtain ⟨pFuture,pPresent,marks⟩ := F.IV62 R E X V K Q L C J g h x i j .future .present
    hg human actual hx different dateI dateJ ri rj reasonI reasonJ fi fj hi hj
  exact F.IV66MatchedOptionComparison D O R C V Q L H h x p q i j
    futureP presentP pFuture pPresent marks pFeasible qFeasible

end EthicaClosed.ThroughIIConstitution

namespace EthicaClosed.FeasibleChoiceOrder
open EthicaPartIII
variable {M : EthicaPartI}

structure PresentFutureBundle (D : FeasibleChoiceOrder M) where
  paysLesserPresentCostForGreaterFutureGood : M.Thing → M.Operation → Prop
  takesLesserPresentGoodCausingGreaterFutureHarm : M.Thing → M.Operation → Prop
  directlyComparableCompleteOption : M.Thing → M.Operation → M.Operation → Prop
  yieldingBundleBetterThanAlternative :
    ∀ h p q, paysLesserPresentCostForGreaterFutureGood h p →
      directlyComparableCompleteOption h p q → D.better h p .present q .present
  escapingFutureHarmBetterThanTemptingBundle :
    ∀ h r s, takesLesserPresentGoodCausingGreaterFutureHarm h r →
      directlyComparableCompleteOption h r s → D.better h s .present r .present

theorem IV66c (D : FeasibleChoiceOrder M) (L : PresentFutureBundle D)
    (h : M.Thing) (p q r s : M.Operation)
    (pOK : D.available h p .present) (qOK : D.available h q .present)
    (rOK : D.available h r .present) (sOK : D.available h s .present)
    (invest : L.paysLesserPresentCostForGreaterFutureGood h p)
    (temptation : L.takesLesserPresentGoodCausingGreaterFutureHarm h r)
    (goodComparison : L.directlyComparableCompleteOption h p q)
    (badComparison : L.directlyComparableCompleteOption h r s) :
    D.rationallyPrefers h p .present q .present ∧ D.rationallyPrefers h s .present r .present := by
  exact ⟨D.IV65 h p q .present .present pOK qOK (L.yieldingBundleBetterThanAlternative h p q invest goodComparison),
    D.IV65 h s r .present .present sOK rOK (L.escapingFutureHarmBetterThanTemptingBundle h r s temptation badComparison)⟩

end EthicaClosed.FeasibleChoiceOrder
