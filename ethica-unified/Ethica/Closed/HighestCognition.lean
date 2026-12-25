import Ethica.Closed.CertainUtility

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency)

structure HighestCognitionLaws (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical) where
  cognitiveTargetOfGood : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  cognitiveTargetOfEffect : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  understandingAtMost : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  goodAtMost : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  virtueAtMost : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  divineKnowledgeHere :
    ∀ h g, F.N.human h → F.M.FiniteDeterminate h → F.M.God g →
      ∃ i, F.M.ideatum i = .existence g ∧ F.N.perceivesOccurrenceIdea h i ∧ F.N.AdequateIdea i ∧
        F.V.evaluation.Good h (F.N.ideaMode i) ∧ cognitiveTargetOfGood h (F.N.ideaMode i) g
  goodInTheComparisonHasActualTarget :
    ∀ h x, F.V.evaluation.Good h x → U.contributesToUnderstanding h x →
      ∃ y, F.M.Exists y ∧ cognitiveTargetOfGood h x y
  virtueInTheComparisonHasActualTarget :
    ∀ h x, F.V.evaluation.VirtuousPower h x → (∃ y, cognitiveTargetOfEffect h x y) →
      ∃ y, F.M.Exists y ∧ cognitiveTargetOfEffect h x y
  divineEffectHasSameTarget :
    ∀ h g i e, F.M.ideatum i = .existence g → F.N.AdequateIdea i →
      F.agency.causedThroughIdea h i e → cognitiveTargetOfEffect h e g
  dependencyBoundsUnderstanding :
    ∀ h g y, F.M.God g → F.M.ConceivedThroughGod g y → understandingAtMost h y g
  comparisonOfGoodsUsesTheirObjects :
    ∀ h x z y g, cognitiveTargetOfGood h x y → cognitiveTargetOfGood h z g →
      U.contributesToUnderstanding h x → U.contributesToUnderstanding h z →
      understandingAtMost h y g → goodAtMost h x z
  comparisonOfVirtuesUsesTheirObjects :
    ∀ h x e y g, cognitiveTargetOfEffect h x y → cognitiveTargetOfEffect h e g →
      understandingAtMost h y g → virtueAtMost h x e

/-- I.15 supplies dependence for actual comparison targets. The
ordering of understanding and its transfer to good and virtue are
separate laws, not consequences of dependence alone. -/
theorem IV28OrdersForSameTargets
    (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
    (H : HighestCognitionLaws F U) (h g j e : F.M.Thing)
    (god : F.M.God g)
    (situates : ∀ y, F.M.Exists y → F.M.InGod g y ∧ F.M.ConceivedThroughGod g y)
    (divineGood : F.V.evaluation.Good h j)
    (targetGood : H.cognitiveTargetOfGood h j g)
    (targetVirtue : H.cognitiveTargetOfEffect h e g)
    (contributes : ∀ x, F.V.evaluation.Good h x → U.contributesToUnderstanding h x) :
    (∀ x, F.V.evaluation.Good h x → H.goodAtMost h x j) ∧
    (∀ x, F.V.evaluation.VirtuousPower h x → (∃ y, H.cognitiveTargetOfEffect h x y) → H.virtueAtMost h x e) := by
  constructor
  · intro x good
    have cx := contributes x good
    obtain ⟨y,actual,target⟩ := H.goodInTheComparisonHasActualTarget h x good cx
    exact H.comparisonOfGoodsUsesTheirObjects h x j y g target targetGood cx
      (contributes j divineGood) (H.dependencyBoundsUnderstanding h g y god (situates y actual).2)
  · intro x virt specified
    obtain ⟨y,actual,target⟩ := H.virtueInTheComparisonHasActualTarget h x virt specified
    exact H.comparisonOfVirtuesUsesTheirObjects h x e y g target targetVirtue
      (H.dependencyBoundsUnderstanding h g y god (situates y actual).2)


theorem IV28 (A : F.asAgency.ConstitutionalContext)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (K : KnowledgeRoutes F.N) (B : KnowledgeKindBridges F.N K R E)
    (C : ThroughIIConstitution.ReflectedCertaintyLaws (F.asAgency.atConstitution A) R)
    (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
    (L : CertainUtilityLaws F A R K C U) (H : HighestCognitionLaws F U)
    (h : F.M.Thing) (human : F.N.human h) (finite : F.M.FiniteDeterminate h) :
    ∃ g i e, F.M.God g ∧ F.M.ideatum i = .existence g ∧ F.V.evaluation.Good h (F.N.ideaMode i) ∧
      F.V.evaluation.VirtuousPower h e ∧ H.cognitiveTargetOfEffect h e g ∧
      (∀ x, F.V.evaluation.Good h x → H.goodAtMost h x (F.N.ideaMode i)) ∧
      (∀ x, F.V.evaluation.VirtuousPower h x → (∃ y, H.cognitiveTargetOfEffect h x y) → H.virtueAtMost h x e) := by
  obtain ⟨g,god,_,situates,_⟩ := EthicaPartI.Extended.I15 F.V.core.toThroughII.I
  obtain ⟨i,tag,seen,adequate,good,targetGood⟩ := H.divineKnowledgeHere h g human finite god
  obtain ⟨e,cause⟩ := (F.asAgency.III01 h i human finite.1 seen).1
  have virtue := (F.IV23 h e i human finite.1 seen cause).2 adequate
  have targetVirtue := H.divineEffectHasSameTarget h g i e tag adequate cause
  have bounds := F.IV28OrdersForSameTargets U H h g (F.N.ideaMode i) e god situates
    good targetGood targetVirtue (fun x gx => (F.IV27 A R E X K B C U L h g x human finite god).1 gx)
  exact ⟨g,i,e,god,tag,good,virtue,targetVirtue,bounds.1,bounds.2⟩


end EthicaClosed.ThroughIVAgency

#print axioms EthicaClosed.ThroughIVAgency.IV28OrdersForSameTargets
