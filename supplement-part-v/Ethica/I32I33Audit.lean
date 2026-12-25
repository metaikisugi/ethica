import Ethica.I32I33Proof
import Ethica.I16Model

namespace EthicaPartI.Audit

def freelyWillingMode : EthicaPartI := { infiniteModes with
  ownNatureSufficesForExistence _ := True
  selfAloneDeterminesAction _ := True
  causes c _ := c = (0 : Nat) ∨ c = (2 : Nat)
  dependsForKnowledge _ _ := True
  includesInKnowledge _ _ := True
}

def freelyWillingCore : CoreModel := ⟨freelyWillingMode,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,
    ⟨fun _ _ _ _ => trivial,fun _ _ none => False.elim (none ⟨(0 : Nat),.inl rfl,rfl⟩)⟩,
    fun _ _ _ => ⟨trivial,trivial⟩,h.a5,h.a6,h.a7⟩⟩

theorem i32GapEvenWhenI23AndI28 :
    ∃ S : CoreModel.{0}, S.val.I23Statement ∧ S.val.I28Statement ∧ ¬ S.val.I32Statement := by
  refine ⟨freelyWillingCore,Extended.I23 infiniteExtended,(fun _ _ n => n.2.1.2.1.elim),?_⟩
  intro all
  exact (all false (2 : Nat) () trivial trivial rfl trivial).2
    ⟨⟨trivial,trivial⟩,⟨.existence (0 : Nat),.inr rfl⟩⟩

def distinctOrdersSameGod : EthicaPartI := { infiniteModes with
  sameDivineOrder w v := w = v
  existsIn w x := w = (false : Bool) ∨ x ≠ (1 : Nat)
}

def distinctOrdersCore : CoreModel := ⟨distinctOrdersSameGod,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,fun x _ => h.a1 x trivial,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i33GapEvenWhenI16I29 :
    ∃ S : CoreModel.{0}, S.val.I16Statement ∧ S.val.I29Statement ∧ (∃ w v x, S.val.existsIn w x ∧ ¬ S.val.existsIn v x) ∧ ¬ S.val.I33Statement := by
  refine ⟨distinctOrdersCore,Extended.I16 infiniteExtended,?_,⟨false,true,(1 : Nat),.inl rfl,fun h => h.elim Bool.noConfusion (fun f => f rfl)⟩,?_⟩
  · refine ⟨(0 : Nat),infiniteGod,?_⟩
    intro x _ w v _ _ same
    have eq : w = v := same
    subst v
    exact ⟨Iff.rfl,fun _ => ⟨Iff.rfl,fun _ h => h.2 trivial⟩⟩
  · rintro ⟨_,_,h⟩
    exact Bool.noConfusion (h false true trivial trivial).1

/-- Under uniqueness, the local form of B100 is logically
    equivalent to same order for this very pair. Its antecedent
    cannot supply an independent argument for that equality. -/
theorem i33B100AtPairIffSameOrder (M : EthicaPartI) (g : M.Thing) (w v : M.Case)
    (god : M.God g) (actual : ∀ d, M.God d → M.Exists d)
    (unique : M.I14c1Statement) :
    ((¬ M.sameDivineOrder w v → ∃ d, M.God d ∧ d ≠ g) ↔ M.sameDivineOrder w v) := by
  obtain ⟨root,_,_,one⟩ := unique
  constructor
  · intro bridge
    exact Classical.byContradiction fun different => by
      obtain ⟨d,divine,ne⟩ := bridge different
      exact ne ((one d (actual d divine) divine.1).trans (one g (actual g god) god.1).symm)
  · intro same different
    exact (different same).elim

/-- Separates the order equality part of I.33 from the conditional
    invariance given by I.29. The converse does not require I.29. -/
theorem i33UnderI29IffAllOrdersSame (M : EthicaPartI) (i29 : M.I29Statement) :
    M.I33Statement ↔ ∀ w v, M.isCase w → M.isCase v → M.sameDivineOrder w v := by
  constructor
  · rintro ⟨_,_,result⟩ w v hw hv
    exact (result w v hw hv).1
  · intro allOrders
    obtain ⟨g,god,invariant⟩ := i29
    refine ⟨g,god,fun w v hw hv => ⟨allOrders w v hw hv,?_⟩⟩
    intro x actual
    have h := invariant x actual w v hw hv (allOrders w v hw hv)
    exact ⟨h.1,fun o => (h.2 o).1⟩

/-- Change only the order relation, not existence, causal inputs
    or output of a single operation. Thus this test does not
    rely on exhibiting an alternative effect. -/
def differentLabelsSameEffects : EthicaPartI := { infiniteModes with
  sameDivineOrder (w : Bool) v := w = v
}

def differentLabelsSameEffectsCore : CoreModel :=
  ⟨differentLabelsSameEffects,by
    obtain ⟨d1,d2,d3,d5,a1,a2,a3,a4,a5,a6,a7⟩ := infiniteCore
    exact ⟨d1,d2,d3,d5,a1,a2,a3,a4,a5,a6,a7⟩⟩

theorem i33DifferentLabelsWithUniqueGodAndSameEffects :
    differentLabelsSameEffects.I11Statement ∧ differentLabelsSameEffects.I14c1Statement ∧
    differentLabelsSameEffects.I16Statement ∧ differentLabelsSameEffects.I29Statement ∧
    (∀ x, differentLabelsSameEffects.existsIn false x ↔ differentLabelsSameEffects.existsIn true x) ∧
    (∀ c t, differentLabelsSameEffects.Given false c t ↔ differentLabelsSameEffects.Given true c t) ∧
    (∀ x o, differentLabelsSameEffects.DeterminateIn false x o ↔
      differentLabelsSameEffects.DeterminateIn true x o) ∧ ¬ differentLabelsSameEffects.I33Statement := by
  have i29 : differentLabelsSameEffects.I29Statement :=
    ⟨(0 : Nat),infiniteGod,fun _ _ _ _ _ _ _ =>
      ⟨Iff.rfl,fun _ => ⟨Iff.rfl,fun _ undone => undone.2 trivial⟩⟩⟩
  exact ⟨Extended.I11 infiniteExtended,Extended.I14c1 infiniteExtended,
    Extended.I16 infiniteExtended,i29,fun _ => Iff.rfl,fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl,fun result =>
      Bool.noConfusion ((i33UnderI29IffAllOrdersSame differentLabelsSameEffects i29).mp
        result false true trivial trivial)⟩

#print axioms i32GapEvenWhenI23AndI28
#print axioms i33GapEvenWhenI16I29
end EthicaPartI.Audit
