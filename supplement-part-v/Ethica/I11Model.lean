import Ethica.I11Proof
import Ethica.EarlyModel

namespace EthicaPartI.Audit

def twoWitnessNat (isNecessary : Bool) : EthicaPartI := { twoWitness with
  Attribute := Nat
  thoughtAttribute _ := False
  ideaUnderAttribute _ _ := True
  expressesAttributeDeterminately _ _ := False
  attributeDefinitionHolds _ _ _ := True
  attributeExistsInReading _ _ _ := False
  constitutiveGround _ _ := false
  attributeExpressedInCase _ _ _ := True
  attributeHoldsAtTime _ _ _ _ := True
  attributeHeldInView _ _ _ := True
  modificationHeldInView _ _ _ := True
  viewConstitutesEffect _ _ _ := True
  viewRelativeToLimiter _ _ _ := False
  divisionConceivedThrough _ _ := False
  Case := Bool
  sameDivineEssenceAcrossCases _ _ _ := True
  sameDivineIntellectAcrossCases _ _ _ := True
  sameDivineVolitionAcrossCases _ _ _ := True
  sameDivineOrder _ _ := True
  actualCase := false
  attemptsToUndoDetermination _ _ _ := False
  aspectTrueInCase _ _ _ := True
  isCase _ := True
  existsIn w _ := isNecessary = true ∨ w = false
  existsAtTime _ _ _ := True
  isAttributeOf _ x := x = false
  expressesInfEternalEssence _ _ := True
  expressesEssenceWithoutNegation _ := True
  attributeNeeds _ _ := False
  physicalBody _ := True
  thought _ := True
  representsAttribute x a := x = false ∧ a = 0
  ofAttribute x a := x = true ∧ a = 1
  followsDirectFromAttribute _ _ := False
  followsUnderModification _ _ _ := False
  operative _ c _ := c = false
  obtains _ _ := True
  wouldPrevent _ _ _ := False
}

theorem twoWitnessNatCore (z : Bool) : CoreLaws (twoWitnessNat z) := by
  constructor
  · intro x
    cases x <;> simp [twoWitnessNat,twoWitness,SelfCause]
  · intro _ _ _ _ _; exact ⟨id,id⟩
  · intro x
    cases x <;> simp [twoWitnessNat,twoWitness]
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

theorem twoWitnessNatGod (z : Bool) : (twoWitnessNat z).God false :=
  ⟨⟨rfl,rfl⟩,⟨id,fun _ _ e => e,fun _ => rfl⟩,fun _ _ => rfl,fun _ _ => trivial⟩

theorem twoWitnessNatBridges : BridgesThroughI15 (twoWitnessNat true) := by
  constructor
  · intro s x _ aff _
    exact ⟨fun e => Bool.noConfusion (aff.1.symm.trans (e ▸ aff.2)),
      aff,aff⟩
  · intro x y sx sy disj _
    exact False.elim (disj ⟨(0 : Nat),sx.1,sy.1⟩)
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
      have k : (twoWitnessNat true).AffectionProfile false .owns true false :=
        ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
      exact Bool.noConfusion ((h .owns true false).mp k).2.2
    · exfalso
      have k : (twoWitnessNat true).AffectionProfile false .owns true false :=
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
  · intro _ _ _; exact ⟨.inl rfl,.inl rfl⟩
  · intro c x h; exact h.1
  · intro x _; exact ⟨false,rfl⟩
  · intro c x sx ne hc
    exact False.elim (ne (hc.trans sx.1.symm))
  · intro c x ne hc
    refine ⟨?_,hc⟩
    cases x
    · exact False.elim (ne hc)
    · rfl
  · intro _ _ _; exact .inl rfl
  · intro _ _ _ _ _ _ h; exact h.elim
  · intro _ _ _ _ _ _ _ h; exact h.elim
  · intro x y
    have I (z : Bool) : (twoWitnessNat true).AttrInjection true z := by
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
  · exact ⟨false,twoWitnessNatGod true⟩
  · intro _ _ _ _ h; exact False.elim (h (.inl rfl))
  · intro _ _ _ _ h; exact False.elim (h (.inl rfl))
  · intro _ h; exact h.elim
  · intro _ _ _ _ _ _ h; exact h.elim
  · intro _ _ _ h; exact h.elim
  · exact ⟨false,.inl rfl⟩
  · intro _ _ _ _ _; exact .inl rfl
  · intro _ _ _ _ no; exact False.elim (no (fun _ _ => .inl rfl))
  · intro _ _ _ _ h; exact h
  · intro _ _ _ _ h; exact h.1.elim
  · intro _ _ _ split; exact split.2.2.2.1.elim
  · intro _ _ _ part _; exact part.elim
  · intro _ _ _ split _ _ _ _ _ _ _; exact split.2.2.2.1.elim
  · intro _ _ _ part _ _; exact part.elim
  · intro _ _ _ split; exact split.2.2.2.1.elim
  · intro _ _ _ split _ _; exact split.2.2.2.1.elim
  · intro _ _ _ _ split _ _ _; exact split.2.2.2.1.elim
  · trivial
  · intro _ _ _ part _; exact part.elim
  · intro _ _ _ _ split; exact split.2.2.2.1.elim
  · intro _ _ _ _ split _; exact split.2.2.2.1.elim
  · intro s _ sx; exact ⟨(0 : Nat),sx.1,trivial⟩
  · intro _ h; exact h.elim
  · intro _ _ sx _; exact ⟨(0 : Nat),sx.1,sx.1,rfl⟩
  · intro _ _ _ _ aff _; exact ⟨(1 : Nat),aff.2,aff.1,rfl⟩
  · intro x _; exact Iff.rfl

theorem modalAbsenceWithD6AndI7 :
    ∃ S : CoreModel.{0},
      (∃ g, S.val.God g ∧ S.val.Exists g ∧ ¬ S.val.conceivableNonexistence g) ∧
      S.val.I07Statement ∧ ¬ S.val.I11Statement := by
  refine ⟨⟨twoWitnessNat false,twoWitnessNatCore false⟩,
    ⟨false,twoWitnessNatGod false,.inr rfl,Bool.noConfusion⟩,
    fun _ sx => sx.1,?_⟩
  rintro ⟨g,_,all⟩
  exact (all true trivial).elim Bool.noConfusion Bool.noConfusion

theorem jointI11Fragment :
    ∃ S : CoreModel.{0}, BridgesThroughI15 S.val ∧
      ∃ g m : S.val.Thing, g ≠ m ∧ S.val.God g ∧ S.val.Exists m ∧
        S.val.Mode m ∧ S.val.ExistsNecessarily g :=
  ⟨⟨twoWitnessNat true,twoWitnessNatCore true⟩,twoWitnessNatBridges,false,true,
    Bool.noConfusion,twoWitnessNatGod true,.inl rfl,
    ⟨false,⟨rfl,rfl⟩,rfl,rfl⟩,fun _ _ => .inl rfl⟩

#print axioms modalAbsenceWithD6AndI7
#print axioms jointI11Fragment
end EthicaPartI.Audit
