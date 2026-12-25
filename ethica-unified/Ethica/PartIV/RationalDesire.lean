import Ethica.PartIV.JudgmentAndAction

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : Vocabulary A} {C : ConatusVocabulary A}

structure DesireScope (V : Vocabulary A) where
  localEffect : M.Thing → M.Thing → M.Thing → M.Operation → Prop
  aimsAt : M.Thing → M.Operation → Prop
  feasibleInSameSituation : M.Thing → M.Operation → Prop
  wholeBenefitRank : M.Thing → M.Operation → Nat
  preservesLocalPattern : M.Thing → M.Thing → M.Operation → Prop
  rationallyOriginates : M.Thing → M.Thing → Prop
  demand : M.Thing → M.Thing → Nat
  capacityForSameEnd : M.Thing → M.Thing → Nat
  properSubpart : M.Thing → M.Thing → Prop
  b60KeepsTheLocalPattern : ∀ h b p o,
    properSubpart p b → localEffect h b p o → aimsAt h o → preservesLocalPattern b p o
  b60ScopeCanExcludeAvailableWholeGood : ∀ h b p o,
    localEffect h b p o → preservesLocalPattern b p o →
    ∃ alternative, feasibleInSameSituation h alternative ∧ wholeBenefitRank h o < wholeBenefitRank h alternative

theorem IV60 (D : DesireScope V) (h b p : M.Thing) (o : M.Operation)
    (proper : D.properSubpart p b) (effect : D.localEffect h b p o) (aim : D.aimsAt h o) :
    D.preservesLocalPattern b p o ∧
      ∃ alternative, D.feasibleInSameSituation h alternative ∧ D.wholeBenefitRank h o < D.wholeBenefitRank h alternative := by
  have localPattern := D.b60KeepsTheLocalPattern h b p o proper effect aim
  exact ⟨localPattern,D.b60ScopeCanExcludeAvailableWholeGood h b p o effect localPattern⟩

theorem localAndGlobalCriteriaCanAgree :
    ∃ localValue wholeValue : Bool → Nat,
      localValue false < localValue true ∧ wholeValue false < wholeValue true :=
  ⟨fun b => if b then 2 else 1,fun b => if b then 4 else 3,by decide,by decide⟩

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : Vocabulary A} {C : ConatusVocabulary A}
variable (K : PracticalEssence V C) (P : PracticalBridges V C K) (B : C.ConatusBridges)

include P B in
theorem IV61 (D : DesireScope V) (h e p : S.val.val.Thing)
    (ah : S.val.val.Exists h) (human : T.val.val.human h)
    (ng : ∀ g, S.val.val.God g → h ≠ g) (effort : C.effectOfPersistence h p)
    (rational : D.rationallyOriginates h e)
    (rationalProfile : D.rationallyOriginates h e → K.reasonDirects h e ∧ K.livedThroughOwnPower h e ∧
      K.preservesThroughOwnPower h e ∧ K.properUtilityBasis h e)
    (fit : ∀ q, V.VirtuousPower h q → D.demand h q ≤ D.capacityForSameEnd h q) :
    ¬ D.capacityForSameEnd h e < D.demand h e :=
  Nat.not_lt_of_ge (fit e ((IV24 S T K P B h ah ng e p human effort).mpr (rationalProfile rational)))

end Extended

/-- Non-excess relative to a personal capacity does not establish a net benefit at every horizon. -/
theorem capacityBoundDoesNotEntailEveryLongRunBenefit :
    ∃ demand capacity : Nat, ∃ benefitLater : Prop, demand ≤ capacity ∧ ¬ benefitLater :=
  ⟨1,2,False,by decide,id⟩

end EthicaPartIV
#print axioms EthicaPartIV.IV60
#print axioms EthicaPartIV.Extended.IV61
