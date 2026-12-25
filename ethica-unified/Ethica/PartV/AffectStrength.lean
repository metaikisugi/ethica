import Ethica.PartV.AffectUnderstanding

namespace EthicaPartV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : EthicaPartIV.Vocabulary A}

theorem V05 (affect ordinary necessary possible contingent : Nat) (strength : 0 < affect)
    (necessaryBelowPlain : necessary < ordinary) (possibleBelowNecessary : possible < necessary)
    (contingentBelowNecessary : contingent < necessary) :
    WeightedAttribution affect necessary < WeightedAttribution affect ordinary ∧
    WeightedAttribution affect possible < WeightedAttribution affect ordinary ∧
    WeightedAttribution affect contingent < WeightedAttribution affect ordinary := by
  have top := III49 affect ordinary necessary strength necessaryBelowPlain
  exact ⟨top,Nat.lt_trans (III49 affect necessary possible strength possibleBelowNecessary) top,
    Nat.lt_trans (III49 affect necessary contingent strength contingentBelowNecessary) top⟩

/-- Knowing a necessary explanation need not change a response unless it
    changes the attribution of this particular episode. -/
theorem V06 (affect apparentSource afterTracing : Nat) (positive : 0 < affect)
    (deconcentrates : afterTracing < apparentSource) :
    WeightedAttribution affect afterTracing < WeightedAttribution affect apparentSource :=
  (III48 affect apparentSource afterTracing positive deconcentrates).2

theorem necessarilyCausedNeedNotBeFeltAsWeaker :
    ∃ explained : Bool → Prop, ∃ strength : Bool → Nat,
      explained true ∧ ¬ explained false ∧ strength false = strength true :=
  ⟨fun b => b = true,fun _ => 3,rfl,by decide,rfl⟩

theorem V07 (R : Vocabulary V) (ax : R.Ax1)
    (h : M.Thing) (rational unsupported : M.Operation) (t : M.Time)
    (rationalActive : R.takesPlace h rational t) (otherActive : R.takesPlace h unsupported t)
    (opposed : R.contraryIn h rational unsupported t)
    (rationalStable : ∀ u, R.later t u → ¬ R.changeIn h rational t u) :
    ∃ u, R.later t u ∧ R.changeIn h unsupported t u ∧ ¬ R.contraryIn h rational unsupported u := by
  obtain ⟨u,later,changes,ends⟩ := ax h rational unsupported t rationalActive otherActive opposed
  exact ⟨u,later,changes.resolve_left (rationalStable u later),ends⟩

def combinedForce (sources : List Nat) : Nat := sources.sum

theorem V08 (sources : List Nat) (extra : Nat) (adds : 0 < extra) :
    combinedForce sources < combinedForce (extra :: sources) := by
  simp [combinedForce]
  omega

theorem V08ByAxiom (R : Vocabulary V) (ax : R.Ax2)
    (earlierEffect enlargedEffect earlierCause enlargedCause : M.Thing) (aspect : M.Operation)
    (earlier current : Nat)
    (small : R.explainedInRespectBy earlierEffect earlierCause aspect)
    (large : R.explainedInRespectBy enlargedEffect enlargedCause aspect)
    (fine : R.causalCapacity earlierCause aspect = earlier)
    (added : R.causalCapacity enlargedCause aspect = current)
    (growth : earlier < current)
    (response : ∀ a b, a < b → R.determinedInRespect aspect a < R.determinedInRespect aspect b) :
    R.effectCapacityInRespect earlierEffect aspect < R.effectCapacityInRespect enlargedEffect aspect := by
  rw [ax earlierEffect earlierCause aspect small,ax enlargedEffect enlargedCause aspect large,fine,added]
  exact response earlier current growth

theorem V08Saturation (capacity : Nat) :
    min capacity capacity = min capacity (capacity + 1) := by
  simp [Nat.min_eq_left (Nat.le_succ capacity)]

/-- Compare average per-cause shares by cross multiplication, with the same
    positive total. The harm order uses actual breadth of attention, not labels. -/
theorem V09 (total narrow wide : Nat) (attentionHarm passivity : Nat → Nat)
    (positiveTotal : 0 < total) (nonemptyNarrow : 0 < narrow) (breadth : narrow < wide)
    (lessHarm : ∀ l r, l < r → attentionHarm r < attentionHarm l)
    (lessPassivity : ∀ l r, attentionHarm l < attentionHarm r → passivity l < passivity r) :
    0 < wide ∧ attentionHarm wide < attentionHarm narrow ∧
      passivity wide < passivity narrow ∧ total * narrow < total * wide :=
  ⟨Nat.lt_trans nonemptyNarrow breadth,
    lessHarm narrow wide breadth,lessPassivity wide narrow (lessHarm narrow wide breadth),
    Nat.mul_lt_mul_of_pos_left breadth positiveTotal⟩

theorem averageDilutionDoesNotBoundEveryCause :
    ∃ a b x y z : Nat, 0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      a + b = x + y + z ∧ a < x ∧ b < x :=
  ⟨6,6,10,1,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : EthicaPartIV.Vocabulary A} {R : Vocabulary V}

theorem V06WithCausalOrder (w v : S.val.val.Case) (n : S.val.val.FiniteOperativeState w)
    (x : S.val.val.Thing) (sameEndpoint : n.val.1 = x) (ax : S.val.val.Exists x)
    (hw : S.val.val.isCase w) (hv : S.val.val.isCase v) (order : S.val.val.sameDivineOrder w v)
    (feel attributed traced : Nat) (positive : 0 < feel)
    (changingAttribution : n.val.1 = x →
      (∀ o, S.val.val.DeterminateIn w x o ↔ S.val.val.DeterminateIn v x o) →
      (∃ p, S.val.val.FiniteOperativePredecessor w p n) → traced < attributed) :
    WeightedAttribution feel traced < WeightedAttribution feel attributed := by
  obtain ⟨_,_,invariant⟩ := EthicaPartI.Extended.I29 S
  have invariance := (invariant x ax w v hw hv order).2
  exact V06 feel attributed traced positive
    (changingAttribution sameEndpoint (fun o => (invariance o).1) (EthicaPartI.Extended.I28FinitePredecessor S w hw n))

theorem V10 (L : AffectOrder R) (Z : AttrDeterminationBridges T.val.val)
    (h c y b : S.val.val.Thing)
    (i j : S.val.val.Idea) (o : S.val.val.Operation)
    (ri : S.val.val.ideatum i = .existence c) (rj : S.val.val.ideatum j = .existence y)
    (body : T.val.val.Body b)
    (ab : S.val.val.Exists b) (ai : S.val.val.Exists (T.val.val.ideaMode i))
    (interferes : Prop) (clearInScope : ¬ interferes)
    (mod1 : A.isBodilyModificationOf c b) (mod2 : A.isBodilyModificationOf y b)
    (canOrder : A.isBodilyModificationOf c b → A.isBodilyModificationOf y b → ¬ interferes → L.localMentalConnection h i j) :
    L.bodilyConnection h c y ∧ ¬ Z.thinkingDeterminesBody i b o := by
  have route := V01 S T L Z h b c y i j o ri rj body ab ai
  exact ⟨route.1.mp (canOrder mod1 mod2 clearInScope),route.2.2⟩
end Extended

end EthicaPartV
#print axioms EthicaPartV.V05
#print axioms EthicaPartV.V06
#print axioms EthicaPartV.V07
#print axioms EthicaPartV.V08
#print axioms EthicaPartV.V08ByAxiom
#print axioms EthicaPartV.V09
#print axioms EthicaPartV.Extended.V10
#print axioms EthicaPartV.Extended.V06WithCausalOrder
