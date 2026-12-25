import Ethica.EarlyCountermodels
import Ethica.EarlyProofs

namespace EthicaPartI.Audit

def twoWitness : EthicaPartI := { blank with
  inItself x := x = false
  inThing x y := x = true ∧ y = false
  conceivedThroughSelf x := x = false
  through x y := x = true ∧ y = false
  isAffectionOf x y := x = true ∧ y = false
  isAttributeOf _ x := x = false
  essenceInvolvesExistence x := x = false
  conceivableNonexistence x := x = true
  causes c _ := c = false
  operative _ c _ := c = false
  obtains _ _ := True
  produces c x := c = false ∧ x = true
  dependsForKnowledge _ c := c = false
  includesInKnowledge _ c := c = false
}

theorem twoWitnessCore : CoreLaws twoWitness := by
  constructor
  · intro x
    cases x <;> simp [twoWitness,SelfCause]
  · intro _ _ _ h; exact False.elim h
  · intro x
    cases x <;> simp [twoWitness]
  · intro x
    constructor
    · rintro ⟨s,hs,hx,hy⟩
      exact ⟨s,fun e => Bool.noConfusion (hx.symm.trans (e ▸ hy)),
        ⟨hx,hy⟩,⟨hx,hy⟩⟩
    · rintro ⟨y,_,h,_⟩
      exact ⟨y,⟨h.2,h.2⟩,h⟩
  · intro x _
    cases x
    · exact .inl rfl
    · exact .inr ⟨false,Bool.noConfusion,rfl,rfl⟩
  · intro x hx
    cases x
    · exact rfl
    · exact False.elim (hx ⟨false,Bool.noConfusion,rfl,rfl⟩)
  · constructor
    · intro _ _ _ _; trivial
    · intro w t no
      exact False.elim (no ⟨false,rfl,rfl⟩)
  · intro c t h; exact ⟨h,h⟩
  · intro x y h; exact False.elim (h trivial)
  · intro _ _; trivial
  · intro x h1 h2; exact Bool.noConfusion (h1.symm.trans h2)


theorem twoWitnessBridges : PriorBridgeFragment twoWitness := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s x _ aff _
    exact ⟨fun e => Bool.noConfusion (aff.1.symm.trans (e ▸ aff.2)),
      aff,aff⟩
  · intro x y sx sy disj _
    exact False.elim (disj ⟨false,sx.1,sy.1⟩)
  · intro c x ne hc
    refine ⟨?_,hc⟩
    cases x
    · exact False.elim (ne hc)
    · rfl
  · intro _ _ h; exact h
  · intro x y _ ne h; exact ⟨y,ne,h,h⟩
  · intro x y _ _ _ _ _ h
    cases x <;> cases y
    · rfl
    · exfalso
      have k : twoWitness.AffectionProfile false .owns true false :=
        ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
      exact Bool.noConfusion ((h .owns true false).mp k).2.2
    · exfalso
      have k : twoWitness.AffectionProfile false .owns true false :=
        ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
      exact Bool.noConfusion ((h .owns true false).mpr k).2.2
    · rfl
  · intro x y _ _ _ sx sy _ _
    exact (sx.1.trans sy.1.symm) ▸ (fun _ => Iff.rfl)
  · intro x _ sx
    exact ⟨(),trivial,congrArg EthicaTarget.existence sx.1.symm⟩
  · intro x y sx sy contrast _ _ _ _
    exfalso
    have same : x = y := sx.1.trans sy.1.symm
    subst y
    rcases contrast with ⟨_,_,_,h | h⟩ <;> exact h.2 h.1
  · intro _ _ _; exact ⟨trivial,trivial⟩
  · intro c x h; exact h.1
  · intro x _; exact ⟨false,rfl⟩
  · intro c x sx ne hc
    exact False.elim (ne (hc.trans sx.1.symm))
  · intro c x ne hc
    refine ⟨?_,hc⟩
    cases x
    · exact False.elim (ne hc)
    · rfl
  · intro _ _ _; trivial
  · intro _ _ _ _ _ _ h; exact h.elim
  · intro _ _ _ _ _ _ _ h; exact h.elim
  · intro x y
    have I (z : Bool) : twoWitness.AttrInjection true z := by
      refine ⟨fun a => False.elim (Bool.noConfusion a.property),?_⟩
      intro a
      exact False.elim (Bool.noConfusion a.property)
    cases x <;> cases y
    · exact .inl ⟨id,fun _ _ e => e⟩
    · exact .inr (I false)
    · exact .inl (I false)
    · exact .inl (I true)
  · intro _ _ _ h; exact h
  · intro _ _ _ _ _ _ h; exact h.elim
  · intro x _; exact Iff.rfl

theorem earlyBridgesSimultaneouslyNontrivial :
    ∃ S : CoreModel.{0}, PriorBridgeFragment S.val ∧ ∃ x y : S.val.Thing,
      x ≠ y ∧ S.val.Exists x ∧ S.val.Exists y ∧
      S.val.Substance x ∧ S.val.Mode y :=
  ⟨⟨twoWitness,twoWitnessCore⟩,twoWitnessBridges,
    false,true,Bool.noConfusion,trivial,trivial,⟨rfl,rfl⟩,
    ⟨false,⟨rfl,rfl⟩,rfl,rfl⟩⟩

#print axioms earlyBridgesSimultaneouslyNontrivial
end EthicaPartI.Audit
