import Ethica.PartIV.Utility

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} {A : EthicaPartIII.Vocabulary N}
variable {V : Vocabulary A}

structure Distribution (U : BodilyUtility V) where
  balancedJoy : M.Thing → M.Thing → Prop
  pervasiveSadness : M.Thing → M.Thing → Prop
  localizedPleasure : M.Thing → M.Thing → Prop
  painfulModifier : M.Thing → M.Thing → M.Thing → Prop
  reliefState : M.Thing → M.Thing → M.Thing → M.Thing
  b42BalancedKeepsForm : ∀ b x, balancedJoy b x → U.maintainsForm b x
  b42PervasiveSadnessLowersRange : ∀ b base x, pervasiveSadness b x →
    U.bodilyRange b x < U.bodilyRange b base
  b43DominatingLocalPleasureReducesOtherAbilities : ∀ h b x base,
    N.directMindObject h b → localizedPleasure b x → U.bodilyRange b x < U.bodilyRange b base
  b43PainCanRelieveSpecificExcess : ∀ b x pain, painfulModifier b x pain →
    U.bodilyRange b x < U.bodilyRange b (reliefState b x pain)

def CapacityExcess {U : BodilyUtility V} (_ : Distribution U) (b x base : M.Thing) : Prop :=
  U.bodilyRange b x < U.bodilyRange b base

theorem IV42 {U : BodilyUtility V} (D : Distribution U)
    (h b base positive negative : M.Thing) (joy : D.balancedJoy b positive)
    (sadness : D.pervasiveSadness b negative) :
    U.benefitsInCapacity h positive ∧ ¬ CapacityExcess D b positive base ∧
      U.harmsInCapacity h negative := by
  have gain := U.b39PreservedFormHasBroaderRange b base positive (D.b42BalancedKeepsForm b positive joy)
  exact ⟨(IV38 U h b base positive gain).1,
    Nat.not_lt_of_ge (Nat.le_of_lt gain),
    (IV38 U h b negative base (D.b42PervasiveSadnessLowersRange b base negative sadness)).2.1⟩

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : Vocabulary A}
variable {C : ConatusVocabulary A} {U : BodilyUtility V} (D : Distribution U)
variable (P : PartialityBridges A) (F : PassionDynamics (V := V) P)

theorem IV43Excess (ax : V.DominanceAxiom C) (h b base : S.val.val.Thing)
    (singular : V.eligibleSingular h) (sameBody : T.val.val.directMindObject h b)
    (localWitness : ∀ x t, A.Suffers h x → V.powerRank h < F.sustainedForce h x t →
      D.localizedPleasure b x) :
    ∃ e, D.localizedPleasure b e ∧ CapacityExcess D b e base ∧ U.harmsInCapacity h e := by
  obtain ⟨x,t,pass,more⟩ := IV06 S T V C P F ax h singular
  have loc := localWitness x t pass more
  have loses := D.b43DominatingLocalPleasureReducesOtherAbilities h b x base sameBody loc
  exact ⟨x,loc,loses,(IV38 U h b x base loses).2.1⟩

theorem IV43 (ax : V.DominanceAxiom C) (h b base : S.val.val.Thing)
    (singular : V.eligibleSingular h) (sameBody : T.val.val.directMindObject h b)
    (localWitness : ∀ x t, A.Suffers h x → V.powerRank h < F.sustainedForce h x t →
      D.localizedPleasure b x)
    (painWitness : ∀ e, D.localizedPleasure b e → CapacityExcess D b e base →
      ∃ p, D.painfulModifier b e p ∧ U.bodilyRange b base ≤ U.bodilyRange b (D.reliefState b e p)) :
    ∃ e p, D.localizedPleasure b e ∧ D.painfulModifier b e p ∧ CapacityExcess D b e base ∧
      U.harmsInCapacity h e ∧ U.benefitsInCapacity h (D.reliefState b e p) ∧
      ¬ CapacityExcess D b (D.reliefState b e p) base := by
  obtain ⟨e,localized,loses,harm⟩ := IV43Excess S T D P F ax h b base singular sameBody localWitness
  obtain ⟨p,pain,recovered⟩ := painWitness e localized loses
  have rescue := D.b43PainCanRelieveSpecificExcess b e p pain
  exact ⟨e,p,localized,pain,loses,harm,(IV38 U h b e _ rescue).1,Nat.not_lt_of_ge recovered⟩

/-- A pain assessed as an episode and the improvement of a subsequent
    state refer to different comparisons. -/
theorem IV43DirectAndIndirect (h b low base e p : S.val.val.Thing)
    (pain : D.painfulModifier b e p) (lower : U.bodilyRange b low < U.bodilyRange b base) :
    U.harmsInCapacity h low ∧ U.benefitsInCapacity h (D.reliefState b e p) :=
  ⟨(IV38 U h b low base lower).2.1,(IV38 U h b e _ (D.b43PainCanRelieveSpecificExcess b e p pain)).1⟩

theorem IV44 (ax : V.DominanceAxiom C) (B : MotivationScale)
    (h b base object : S.val.val.Thing) (singular : V.eligibleSingular h)
    (sameBody : T.val.val.directMindObject h b)
    (localWitness : ∀ x t, A.Suffers h x → V.powerRank h < F.sustainedForce h x t →
      D.localizedPleasure b x)
    (loveOf : S.val.val.Thing → S.val.val.Thing → Prop)
    (sameExternalCause : ∀ e, D.localizedPleasure b e → loveOf e object)
    (measure : S.val.val.Thing → Nat)
    (compare : ∀ e, CapacityExcess D b e base → measure base < measure e) :
    ∃ e, loveOf e object ∧ CapacityExcess D b e base ∧
      B.desireScale .love (measure base) < B.desireScale .love (measure e) := by
  obtain ⟨e,loc,excess,_⟩ := IV43Excess S T D P F ax h b base singular sameBody localWitness
  exact ⟨e,sameExternalCause e loc,excess,III37 B .love _ _ (compare e excess)⟩

end Extended

/-- A change and a gain in responsiveness need not coincide, even with equal increments. -/
theorem matchingIncrementsDoNotPreserveRatio :
    ∃ a b inc : Nat, 0 < a ∧ 0 < b ∧ 0 < inc ∧ a * (b+inc) ≠ b * (a+inc) :=
  ⟨1,2,1,by decide,by decide,by decide,by decide⟩

theorem strongerLocalEpisodeNeedNotLowerTotalCapacity :
    ∃ localForce globalCapacity : Bool → Nat,
      localForce false < localForce true ∧ globalCapacity false ≤ globalCapacity true :=
  ⟨fun b => if b then 3 else 1,fun _ => 2,by decide,by decide⟩

end EthicaPartIV
#print axioms EthicaPartIV.IV42
#print axioms EthicaPartIV.Extended.IV43
#print axioms EthicaPartIV.Extended.IV43DirectAndIndirect
#print axioms EthicaPartIV.Extended.IV44
#print axioms EthicaPartIV.Extended.IV43Excess
