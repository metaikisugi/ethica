import Ethica.I32I33Proof
import Ethica.JointFiniteModel

namespace EthicaPartI
variable (M : EthicaPartI)

def NoVacuum : Prop := ∀ s p q, ¬ M.vacuumGapBetweenParts s p q

def HasTwoViewedParts (v : EthicaQuantityView) (x : M.Thing) : Prop :=
  ∃ p q, p ≠ q ∧ M.viewedPartOf v p x ∧ M.viewedPartOf v q x

def SelectivelyCanWithhold (w : M.Case) (g x : M.Thing) : Prop :=
  M.Given w g (.existence x) ∧ ¬ M.obtains w (.existence x)

namespace Extended
variable (S : ExtendedModel)

/-- CNR 597–606. The no-vacuum premise is the interlocutor's premise,
    not a consequence of the substance definition. -/
theorem I15sNoVacuumRulesOutIndependentParts (s : S.val.val.Thing)
    (sx : S.val.val.Substance s) (body : S.val.val.physicalBody s)
    (noGap : S.val.val.NoVacuum) : S.val.val.Indivisible s := by
  rintro ⟨p,q,cut⟩
  exact noGap s p q (S.property.b15sSeparatedRealPartWouldLeaveGap s p q body cut
    (S.property.b15sRealPartsAdmitSeparation s p q sx cut))

/-- CNR 607–629: the view of a body as a partite mode does not assert a
    partition of substance. Water's modal parts are not substantial parts. -/
theorem I15sModeDivisionNotSubstantialDivision (g x : S.val.val.Thing)
    (hg : S.val.val.God g) (body : S.val.val.physicalBody g)
    (m : S.val.val.Mode x)
    (imag : S.val.val.HasTwoViewedParts .imagined x) :
    S.val.val.HasTwoViewedParts .imagined x ∧ ¬ S.val.val.Substance x ∧
      S.val.val.UnlimitedInKind g ∧ S.val.val.Indivisible g := by
  have bodyDiv := I15ScholCorporealAsSubstance S g hg.1 body
  exact ⟨imag,ModeCannotBeSubstance S x m,bodyDiv.1,bodyDiv.2.1⟩

/-- CNR 630–636. The thesis that extension is affected from outside God
    cannot follow even supposing divisibility; I.17 excludes such a source. -/
theorem I15sCorporealSubstanceNotDeterminedFromOutside (g : S.val.val.Thing)
    (hg : S.val.val.God g) :
    ∀ c, c ≠ g → ¬ S.val.val.externallyFixesOperation c g :=
  (I17 S g hg).2

/-- CNR 696–702. Fixed sufficient cause is not a selectable cause with
    its effect removed. This uses the first half of A3. -/
theorem I17sNoSelectiveWithholdingOfGivenEffect (w : S.val.val.Case)
    (g x : S.val.val.Thing) : ¬ S.val.val.SelectivelyCanWithhold w g x :=
  fun h => h.2 ((Core.A3 S.val).1 w g (.existence x) h.1)

/-- CNR 716–731. Proving unlimited production does not identify an
    inexhaustible stock of future discretionary choices. -/
theorem I17sUniversalProductivePower (g : S.val.val.Thing) (hg : S.val.val.God g) :
    (∀ x, S.val.val.inIntellectScope x → S.val.val.causes g (.existence x)) ∧
      ∃ f : Nat → S.val.val.Thing,
        (∀ i j, f i = f j → i = j) ∧ ∀ i, S.val.val.causes g (.existence (f i)) := by
  obtain ⟨f,inj,sem⟩ := (I16 S g hg).2
  exact ⟨I16c1 S g hg, f,inj,fun i => I16c1 S g hg (f i) (sem i).1⟩

/-- CNR 732–768, conditional on identifying the constitutive facility
    with God's bearer role. I.16c1 supplies existence causation; the
    objective-essence move is separate, not borrowed from later I.25. -/
theorem I17sDifferenceInEssenceAndExistence (g d x : S.val.val.Thing)
    (hg : S.val.val.God g)
    (faculty : S.val.val.isConstitutiveIntellect g d ∨ S.val.val.isConstitutiveVolition g d)
    (hx : S.val.val.Exists x) (mode : S.val.val.Mode x) :
    S.val.val.causes d (.essence x) ∧ S.val.val.causes d (.existence x) ∧
      ¬ S.val.val.sameEssenceInComparison d x ∧ ¬ S.val.val.sameExistenceInComparison d x := by
  have dg := S.property.b17sConstitutiveFacilitySameBearer g d hg faculty
  have diff : x ≠ g := fun eq => ModeCannotBeSubstance S x mode (eq.symm ▸ hg.1)
  have de : d ≠ x := fun eq => diff (eq.symm.trans dg)
  have e := S.property.b17sObjectiveEssenceInConstitutiveFacilityIsCaused g d x hg faculty
    (S.property.b17sConstitutiveFacilityReceivesObjectiveEssence g d x hg faculty hx mode)
  have v : S.val.val.causes d (.existence x) :=
    dg.symm ▸ I16c1 S g hg x (S.property.b18ActualEffectInIntellectScope g x hg hx diff)
  exact ⟨e,v,S.property.b17sEssenceEffectDiffersRespectively d x de e,
    S.property.b17sExistenceEffectDiffersRespectively d x de v⟩

end Extended

namespace Audit
theorem mixedWaterExample :
    finiteAndInfinite.waterAsMode (3 : Nat) ∧
      finiteAndInfinite.HasTwoViewedParts .imagined (3 : Nat) ∧
      ¬ finiteAndInfinite.Substance (3 : Nat) ∧
      finiteAndInfinite.Indivisible (0 : Nat) := by
  have mode : finiteAndInfinite.Mode (3 : Nat) :=
    ⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (3 : Nat) ≠ 0),rfl⟩
  have partite : finiteAndInfinite.HasTwoViewedParts .imagined (3 : Nat) :=
    ⟨(4 : Nat),(5 : Nat),(by decide : (4 : Nat) ≠ 5),
      ⟨rfl,rfl,.inl rfl⟩,⟨rfl,rfl,.inr rfl⟩⟩
  have run := Extended.I15sModeDivisionNotSubstantialDivision mixedExtended
      (0 : Nat) (3 : Nat) mixedGod trivial mode partite
  exact ⟨rfl,run.1,run.2.1,run.2.2.2⟩

theorem mixedConstitutiveIntellectNotHumanIntellect :
    finiteAndInfinite.isConstitutiveIntellect (0 : Nat) (0 : Nat) ∧
      finiteAndInfinite.actualIntellect (1 : Nat) ∧
      ¬ finiteAndInfinite.sameEssenceInComparison (0 : Nat) (1 : Nat) ∧
      ¬ finiteAndInfinite.sameExistenceInComparison (0 : Nat) (1 : Nat) := by
  have mode : finiteAndInfinite.Mode (1 : Nat) :=
    ⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (1 : Nat) ≠ 0),rfl⟩
  have proof := Extended.I17sDifferenceInEssenceAndExistence mixedExtended
    (0 : Nat) (0 : Nat) (1 : Nat) mixedGod (.inl ⟨rfl,rfl⟩) trivial mode
  exact ⟨⟨rfl,rfl⟩,rfl,proof.2.2⟩
end Audit
end EthicaPartI

#print axioms EthicaPartI.Audit.mixedWaterExample
#print axioms EthicaPartI.Audit.mixedConstitutiveIntellectNotHumanIntellect

namespace EthicaPartI.Audit

/-- An interpretation with no gaps but two real parts. It also admits
    separation abstractly; the gap-producing step is still independent. -/
def splitWithoutVacuum : EthicaPartI := { infiniteModes with
  properPartOf p s := s = (0 : Nat) ∧ (p = (1 : Nat) ∨ p = (2 : Nat))
  partCanBeAbsentWhileOtherRemains _ _ _ := True
}

def splitWithoutVacuumCore : CoreModel := ⟨splitWithoutVacuum, by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i15sNoVacuumDoesNotByItselfRuleOutDivision :
    ∃ S : CoreModel.{0}, S.val.NoVacuum ∧
    (∀ s p q, S.val.Substance s → S.val.TwoPartDivision s p q →
      S.val.partCanBeAbsentWhileOtherRemains s p q) ∧
    ∃ s, S.val.Substance s ∧ S.val.physicalBody s ∧ ¬ S.val.Indivisible s := by
  refine ⟨splitWithoutVacuumCore,(fun _ _ _ h => h),
    (fun _ _ _ _ _ => trivial),(0 : Nat),⟨rfl,rfl⟩,trivial,?_⟩
  intro indiv
  apply indiv
  refine ⟨(1 : Nat),(2 : Nat),
    (by decide : (1 : Nat) ≠ 0),(by decide : (2 : Nat) ≠ 0),
    (by decide : (1 : Nat) ≠ 2),⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,?_,?_⟩
  · rintro ⟨r,h1,h2⟩
    have r1 : r = (1 : Nat) := h1.resolve_right (fun h => (by decide : (1 : Nat) ≠ 0) h.1)
    have r2 : r = (2 : Nat) := h2.resolve_right (fun h => (by decide : (2 : Nat) ≠ 0) h.1)
    exact (by decide : (1 : Nat) ≠ 2) (r1.symm.trans r2)
  · intro r h
    exact h.2.elim
      (fun e => .inl ⟨(1 : Nat),.inl e.symm,.inl rfl⟩)
      (fun e => .inr ⟨(2 : Nat),.inl e.symm,.inl rfl⟩)

end EthicaPartI.Audit

#print axioms EthicaPartI.Audit.i15sNoVacuumDoesNotByItselfRuleOutDivision
