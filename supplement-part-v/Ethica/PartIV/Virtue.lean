import Ethica.PartIV.ReasonAndDesire
import Ethica.PartIII.Conduct

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N}

structure PracticalEssence (V : Vocabulary A) (C : ConatusVocabulary A) where
  judgedGood : M.Thing → M.Thing → Prop
  judgedBad : M.Thing → M.Thing → Prop
  seeksByOwnLaws : M.Thing → M.Thing → M.Time → Prop
  avoidsByOwnLaws : M.Thing → M.Thing → M.Time → Prop
  desiresLivingWell : M.Thing → Prop
  desiresActualLife : M.Thing → Prop
  priorInConception : M.Thing → M.Thing → M.Thing → Prop
  properUtilityBasis : M.Thing → M.Thing → Prop
  reasonDirects : M.Thing → M.Thing → Prop
  livedThroughOwnPower : M.Thing → M.Thing → Prop
  preservesThroughOwnPower : M.Thing → M.Thing → Prop
  preservativeCapacity : M.Thing → Nat
  virtueDegree : M.Thing → Nat
  neglectsPreservation : M.Thing → Prop
  impotentInPreservation : M.Thing → Prop

structure PracticalBridges (V : Vocabulary A) (C : ConatusVocabulary A)
    (K : PracticalEssence V C) where
  b20VirtueOrderPreservesCapacityOrder : ∀ h k,
    K.preservativeCapacity h < K.preservativeCapacity k → K.virtueDegree h < K.virtueDegree k
  b20NeglectShowsImpotence : ∀ h, K.neglectsPreservation h → K.impotentInPreservation h
  b21DesiringWellExpressesActualEssence : ∀ h, K.desiresLivingWell h →
    ∃ e, C.effectOfActualEssence h e
  b21SameEndInPersistentEffort : ∀ h e, K.desiresLivingWell h →
    C.effectOfPersistence h e → K.desiresActualLife h
  b22EssenceCannotPrecedeItself : ∀ h e, ¬ K.priorInConception h e e
  b22VirtueUsesThisEssence : ∀ h e, V.VirtuousPower h e → C.effectOfActualEssence h e
  b22PriorityWouldTransferToSameEssence : ∀ h e k, C.effectOfPersistence h e →
    C.effectOfPersistence h k → K.priorInConception h e k → K.priorInConception h e e
  b22cVirtueIsAnInstanceOfLivingWell : ∀ h e, V.VirtuousPower h e → K.desiresLivingWell h
  b22cLivingDesireSuppliesUtilityBasis : ∀ h e, V.VirtuousPower h e →
    K.desiresActualLife h → K.properUtilityBasis h e
  b23PartialEffectNotThroughOwnLaws : ∀ h e, A.Suffers h e → ¬ V.explicableThroughOwnLaws h e
  b23AdequateAgencySatisfiesOwnLaws : ∀ h e, A.Acts h e →
    M.EffectFollowsFromNature h e ∧ V.explicableThroughOwnLaws h e
  b24VirtueGivesAgency : ∀ h e, V.VirtuousPower h e → A.Acts h e
  b24AdequateProximateOriginIsRational : ∀ h e, V.VirtuousPower h e → A.Acts h e → K.reasonDirects h e
  b24ThisAgencyCountsAsLivingAndPreservation : ∀ h e, V.VirtuousPower h e →
    K.livedThroughOwnPower h e ∧ K.preservesThroughOwnPower h e
  b24RationalOriginSufficesForThisEffect : ∀ h e, K.reasonDirects h e → A.Acts h e

section
variable {V : Vocabulary A} {C : ConatusVocabulary A} (K : PracticalEssence V C)
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E} {R : PreservationImages D}

/-- Keep subjective evaluation distinct from D1–2 verified usefulness. -/
theorem IV19 (O : EvaluativeAwareness V) (G : ConductBridges R)
    (h x : M.Thing) (t : M.Time)
    (positive : K.judgedGood h x → ∃ y, V.Good h y ∧
      (O.awarePositiveOf h y → D.Benefit h y t ∧ E.attributesExternally h x y t))
    (negative : K.judgedBad h x → ∃ r y z, V.Bad h r ∧
      (O.awareNegativeOf h r → D.Hates h x t ∧ R.picturesDestroyed h x y t ∧
        E.attributesExternally h z y t ∧ G.presentsRemovalAsOutcome h z x t))
    (seek : G.intendsToBringAbout h x t → K.seeksByOwnLaws h x t)
    (avoid : G.intendsToRemove h x t → K.avoidsByOwnLaws h x t) :
    (K.judgedGood h x → K.seeksByOwnLaws h x t) ∧
      (K.judgedBad h x → K.avoidsByOwnLaws h x t) := by
  constructor
  · intro good
    obtain ⟨y,holds,link⟩ := positive good
    obtain ⟨joy,cause⟩ := link ((IV08 O h y).1.mp holds)
    exact seek (G.III28Promote h x y t joy cause)
  · intro bad
    obtain ⟨r,y,z,holds,link⟩ := negative bad
    obtain ⟨hate,image,cause,aim⟩ := link ((IV08 O h r).2.mp holds)
    exact avoid (G.III28Remove h x y z t hate image cause aim)
end

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : Vocabulary A}
variable {C : ConatusVocabulary A} (K : PracticalEssence V C)
variable (B : PracticalBridges V C K) (CB : C.ConatusBridges)
variable (h : S.val.val.Thing) (actual : S.val.val.Exists h)
variable (nongod : ∀ g, S.val.val.God g → h ≠ g)

include B CB actual nongod in
theorem IV20 (k : S.val.val.Thing) :
    C.SameOperativeProfile h ∧
    (K.preservativeCapacity h < K.preservativeCapacity k → K.virtueDegree h < K.virtueDegree k) ∧
    (K.neglectsPreservation h → K.impotentInPreservation h) :=
  ⟨(EthicaPartIII.Extended.III07 S T C CB h actual nongod).1,
    B.b20VirtueOrderPreservesCapacityOrder h k,B.b20NeglectShowsImpotence h⟩

include B CB actual nongod in
theorem IV21 : K.desiresLivingWell h → K.desiresActualLife h := by
  intro well
  obtain ⟨e,ess⟩ := B.b21DesiringWellExpressesActualEssence h well
  exact B.b21SameEndInPersistentEffort h e well
    (((EthicaPartIII.Extended.III07 S T C CB h actual nongod).1 e).mp ess)

include B CB actual nongod in
theorem IV22 (e p : S.val.val.Thing) (virtue : V.VirtuousPower h e)
    (effort : C.effectOfPersistence h p) : ¬ K.priorInConception h e p := by
  intro prior
  have persisted := ((EthicaPartIII.Extended.III07 S T C CB h actual nongod).1 e).mp
    (B.b22VirtueUsesThisEssence h e virtue)
  exact B.b22EssenceCannotPrecedeItself h e (B.b22PriorityWouldTransferToSameEssence h e p persisted effort prior)

include B CB actual nongod in
/-- The first/non-preceded and necessary aspects of the foundation.
    Does not infer uniqueness among arbitrary incomparable candidates. -/
theorem IV22c (e p : S.val.val.Thing) (virtue : V.VirtuousPower h e)
    (effort : C.effectOfPersistence h p) :
    ¬ K.priorInConception h e p ∧ K.properUtilityBasis h e :=
  ⟨IV22 S T K B CB h actual nongod e p virtue effort,
    B.b22cLivingDesireSuppliesUtilityBasis h e virtue
      (IV21 S T K B CB h actual nongod (B.b22cVirtueIsAnInstanceOfLivingWell h e virtue))⟩

include B actual in
theorem IV23 (U : AgencyBridges T.val.val A)
    (H : HumanEssenceBridges T.val.val) (MB : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val)
    (e : S.val.val.Thing) (i : S.val.val.Idea) (human : T.val.val.human h)
    (seen : T.val.val.perceivesOccurrenceIdea h i) (origin : U.causedThroughIdea h i e) :
    (¬ T.val.val.AdequateIdea i → ¬ V.VirtuousPower h e) ∧
    (T.val.val.AdequateIdea i → V.VirtuousPower h e) := by
  obtain ⟨act,pass⟩ := (EthicaPartIII.Extended.III01 S T A U H MB P h human actual i seen).2 e origin
  exact ⟨fun bad virt => B.b23PartialEffectNotThroughOwnLaws h e (pass bad) virt.2.2,
    fun good => ⟨human, B.b23AdequateAgencySatisfiesOwnLaws h e (act good)⟩⟩

include B CB actual nongod in
theorem IV24 (e p : S.val.val.Thing) (human : T.val.val.human h)
    (effort : C.effectOfPersistence h p) :
    V.VirtuousPower h e ↔ K.reasonDirects h e ∧ K.livedThroughOwnPower h e ∧
      K.preservesThroughOwnPower h e ∧ K.properUtilityBasis h e := by
  constructor
  · intro virt
    obtain ⟨life,preserved⟩ := B.b24ThisAgencyCountsAsLivingAndPreservation h e virt
    exact ⟨B.b24AdequateProximateOriginIsRational h e virt (B.b24VirtueGivesAgency h e virt),
      life,preserved,(IV22c S T K B CB h actual nongod e p virt effort).2⟩
  · intro right
    exact ⟨human,B.b23AdequateAgencySatisfiesOwnLaws h e (B.b24RationalOriginSufficesForThisEffect h e right.1)⟩
end Extended

/-- Not being preceded does not select a unique first among incomparable candidates. -/
theorem irreducibleConceptionsNeedNotBeUnique :
    ∃ prior : Bool → Bool → Prop, (∀ x, ¬ prior x x) ∧
      (∀ x, ¬ prior x false) ∧ (∀ x, ¬ prior x true) ∧ false ≠ true :=
  ⟨fun _ _ => False,fun _ => id,fun _ => id,fun _ => id,by decide⟩

end EthicaPartIV

#print axioms EthicaPartIV.IV19
#print axioms EthicaPartIV.Extended.IV20
#print axioms EthicaPartIV.Extended.IV21
#print axioms EthicaPartIV.Extended.IV22
#print axioms EthicaPartIV.Extended.IV22c
#print axioms EthicaPartIV.Extended.IV23
#print axioms EthicaPartIV.Extended.IV24
