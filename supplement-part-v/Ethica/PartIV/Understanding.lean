import Ethica.PartIV.Virtue

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} {A : EthicaPartIII.Vocabulary N}

structure Understanding (V : Vocabulary A) (C : ConatusVocabulary A)
    (K : PracticalEssence V C) where
  aimsUltimatelyOutside : M.Thing → M.Thing → M.Thing → Prop
  externalMeans : M.Thing → M.Thing → Prop
  understandsIn : M.Thing → M.Idea → Prop
  contributesToUnderstanding : M.Thing → M.Thing → Prop
  impedesUnderstanding : M.Thing → M.Thing → Prop
  rationallyJudgesUseful : M.Thing → M.Thing → Prop
  evaluatesTarget : M.Thing → M.Idea → M.Thing → Prop
  treatsAsUsefulInThisEffort : M.Thing → M.Idea → M.Thing → Prop
  b25ForeignEndWouldNotIssueFromSameEssence :
    ∀ h e x, C.tendsToPersist h → K.preservesThroughOwnPower h e →
      aimsUltimatelyOutside h e x → ¬ C.effectOfActualEssence h e
  b26AdequateDerivationIsUnderstanding : ∀ h i,
    N.perceivesOccurrenceIdea h i → N.AdequateIdea i → understandsIn h i
  b26RationalUsefulnessBelongsToSomePreservativeEffort : ∀ h x,
    rationallyJudgesUseful h x → ∃ i e, understandsIn h i ∧
      treatsAsUsefulInThisEffort h i x ∧ K.preservesThroughOwnPower h e ∧ C.effectOfPersistence h e
  b26InThisScopeNotContributingWouldMakeItAnUltimateEnd : ∀ h x i e,
    understandsIn h i → treatsAsUsefulInThisEffort h i x → K.preservesThroughOwnPower h e →
    ¬ contributesToUnderstanding h x → aimsUltimatelyOutside h e x
  b27GoodCertifiedByAdequateEvaluation : ∀ h x, V.Good h x → ∃ i,
    N.perceivesOccurrenceIdea h i ∧ M.isTrueIdea i ∧ N.AdequateIdea i ∧ evaluatesTarget h i x
  b27GoodEvaluationPreservesSameTarget : ∀ h x i,
    V.Good h x → understandsIn h i → evaluatesTarget h i x → rationallyJudgesUseful h x
  b27ObstructionInheritedOnlyForSpecifiedBenefit : ∀ h x y,
    V.blocksHaving h x y → V.certainlyKnowsObstruction h x y →
      contributesToUnderstanding h y → impedesUnderstanding h x

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : Vocabulary A} {C : ConatusVocabulary A}
variable {K : PracticalEssence V C} (U : Understanding V C K) (B : C.ConatusBridges)

include B in
theorem IV25 (h e x : S.val.val.Thing) (actual : S.val.val.Exists h)
    (nongod : ∀ g, S.val.val.God g → h ≠ g)
    (preserves : K.preservesThroughOwnPower h e) (effort : C.effectOfPersistence h e) :
    ¬ U.aimsUltimatelyOutside h e x := by
  have tends := EthicaPartIII.Extended.III06 S T C B h actual nongod
  have ess := ((EthicaPartIII.Extended.III07 S T C B h actual nongod).1 e).mpr effort
  exact fun ultimate => U.b25ForeignEndWouldNotIssueFromSameEssence h e x tends preserves ultimate ess

include B in
/-- The conceptual-priority route does not assume that incomparable foundations are unique. -/
theorem IV25FromPriority (P : PracticalBridges V C K) (h e p x : S.val.val.Thing)
    (actual : S.val.val.Exists h) (nongod : ∀ g, S.val.val.God g → h ≠ g)
    (virtue : V.VirtuousPower h e) (effort : C.effectOfPersistence h p)
    (transfer : U.aimsUltimatelyOutside h e x → K.priorInConception h e p) :
    ¬ U.aimsUltimatelyOutside h e x :=
  fun outside => (IV22c S T K P B h actual nongod e p virtue effort).1 (transfer outside)

include B in
theorem IV26 (h : S.val.val.Thing) (actual : S.val.val.Exists h)
    (nongod : ∀ g, S.val.val.God g → h ≠ g) :
    ∀ x, U.rationallyJudgesUseful h x → U.contributesToUnderstanding h x := by
  intro x useful
  obtain ⟨i,e,understands,relation,preserves,effort⟩ :=
    U.b26RationalUsefulnessBelongsToSomePreservativeEffort h x useful
  exact Classical.byContradiction (fun lacks =>
    IV25 S T U B h e x actual nongod preserves effort
      (U.b26InThisScopeNotContributingWouldMakeItAnUltimateEnd h x i e understands relation preserves lacks))

theorem IV26FromAdequateDerivation (H : HumanEssenceBridges T.val.val)
    (MB : MindConstitutionBridges T.val.val) (P : MindPartBridges T.val.val)
    (D : DerivationBridges T.val.val) (h : S.val.val.Thing) (human : T.val.val.human h)
    (actual : S.val.val.Exists h) (ps : List S.val.val.Idea) (i : S.val.val.Idea)
    (derive : D.followsInMind ps i h)
    (prem : ∀ p ∈ ps, T.val.val.perceivesOccurrenceIdea h p ∧ T.val.val.AdequateIdea p) :
    U.understandsIn h i := by
  obtain ⟨seen,adequate⟩ := EthicaPartII.Extended.II40 S T H MB P D h human actual ps i derive prem
  exact U.b26AdequateDerivationIsUnderstanding h i seen adequate

include B in
theorem IV27 (h x : S.val.val.Thing) (actual : S.val.val.Exists h)
    (nongod : ∀ g, S.val.val.God g → h ≠ g) :
    (V.Good h x → U.contributesToUnderstanding h x) ∧
      (V.Bad h x → U.impedesUnderstanding h x) := by
  have goodCase (y : S.val.val.Thing) (good : V.Good h y) : U.contributesToUnderstanding h y := by
    obtain ⟨i,seen,_,adequate,target⟩ := U.b27GoodCertifiedByAdequateEvaluation h y good
    exact IV26 S T U B h actual nongod y
      (U.b27GoodEvaluationPreservesSameTarget h y i good (U.b26AdequateDerivationIsUnderstanding h i seen adequate) target)
  exact ⟨goodCase x,fun ⟨y,good,blocks,known⟩ =>
    U.b27ObstructionInheritedOnlyForSpecifiedBenefit h x y blocks known (goodCase y good)⟩
end Extended

/-- Using a thing as a means does not make it the final end. -/
theorem externalAidWithoutForeignUltimateEnd :
    ∃ aids ultimate : Bool → Prop, aids true ∧ ¬ ultimate true :=
  ⟨fun x => x = true,fun x => x = false,rfl,by decide⟩

/-- An effect's intrinsic origin alone does not tell us what it is for. -/
theorem intrinsicOriginAloneLeavesUltimateEndOpen :
    ∃ intrinsic ultimate : Bool → Prop, (∀ e, intrinsic e) ∧ ultimate true :=
  ⟨fun _ => True,fun x => x = true,fun _ => trivial,rfl⟩

end EthicaPartIV

#print axioms EthicaPartIV.Extended.IV25
#print axioms EthicaPartIV.Extended.IV25FromPriority
#print axioms EthicaPartIV.Extended.IV26
#print axioms EthicaPartIV.Extended.IV26FromAdequateDerivation
#print axioms EthicaPartIV.Extended.IV27
