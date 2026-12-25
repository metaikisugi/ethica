import Ethica.I16Proof

namespace EthicaPartI.Audit

def infiniteModes : EthicaPartI where
  Thing := Nat
  Attribute := Nat
  Kind := Unit
  Case := Bool
  Time := Unit
  Operation := Unit
  Idea := Unit
  DefinitionCase := Unit
  Aspect := Bool
  sameDivineOrder _ _ := True
  isVolition x := x = 2
  isDesire x := x = 3
  isLove x := x = 4
  thoughtAttribute a := a = 1
  actualIntellect x := x = 1
  ideaInIntellect _ _ := True
  ideaUnderAttribute _ _ := True
  actualCase := false
  isCase _ := True
  existsIn _ _ := True
  existsAtTime _ _ _ := True
  inItself x := x = 0
  inThing x y := x ≠ 0 ∧ y = 0
  conceivedAsSubstance x := x = 0
  conceivedThroughSelf x := x = 0
  through x y := x ≠ 0 ∧ y = 0
  sharesFeature _ _ := True
  isAffectionOf x s := x ≠ 0 ∧ s = 0
  isAttributeOf _ x := x = 0
  attributeNeeds _ _ := False
  expressesInfEternalEssence _ _ := True
  expressesEssenceWithoutNegation _ := True
  essenceInvolvesDuration _ := False
  ultimateConserves c _ := c = 0
  expressesAttributeDeterminately x a := x ≠ 0 ∧ a = 1
  essenceInvolvesExistence x := x = 0
  conceivableNonexistence x := x ≠ 0
  sameNatureInKind _ _ _ := False
  canLimit _ _ _ := False
  moreReality _ _ := False
  isPositive x := x = 1
  properPartOf _ _ := False
  divisionConceivedThrough _ _ := False
  samePartMagnitude _ _ := False
  sharesWholeNature _ _ := False
  physicalBody _ := True
  thought _ := True
  inView _ _ := False
  ownNatureSufficesForExistence x := x = 0
  selfAloneDeterminesAction x := x = 0
  externallyFixesExistence _ _ := False
  incitesAction c x := c = x
  isNaturePerfectionOf c x := c = x
  externallyFixesOperation _ _ := False
  admissibleDefinitionReading _ := True
  ownDefinitionHolds _ _ := True
  existsInDefinitionReading _ _ := True
  attributeDefinitionHolds _ _ _ := True
  attributeExistsInReading _ _ _ := True
  powerAspect _ := false
  aspectIncludesThing _ p _ := p = false
  conceivedInPowerOf _ g := g = 0
  expressesAspectDeterminately x g p := x ≠ 0 ∧ g = 0 ∧ p = false
  followsFromFiniteNature x y := x ≠ 0 ∧ y = Nat.succ x
  essenceAspect _ := false
  existenceAspect _ := false
  constitutiveGround _ _ := false
  aspectTrueInReading _ _ _ := True
  aspectTrueInCase _ _ _ := True
  attributeExpressedInCase _ _ _ := True
  attributeHoldsAtTime _ _ _ _ := True
  attributeHeldInView _ _ _ := True
  modificationHeldInView _ _ _ := True
  viewConstitutesEffect _ _ _ := True
  viewRelativeToLimiter _ _ _ := False
  causes c _ := c = 0
  operative _ c _ := c = 0
  obtains _ _ := True
  produces c x := c = 0 ∧ x ≠ 0
  dependsForKnowledge _ c := c = 0
  includesInKnowledge _ c := c = 0
  isTrueIdea _ := True
  ideatum _ := .existence 0
  agreesWith _ _ := True
  representsAttribute x a := x = 0 ∧ a = 0
  ofAttribute x a := x ≠ 0 ∧ a = 1
  followsDirectFromAttribute _ x := x = 1
  followsUnderModification _ m x := m = 1 ∧ x ≠ 0 ∧ x ≠ 1
  definitionalConsequence g x := g = 0 ∧ x ≠ 0
  followsFromNature g x := g = 0 ∧ x ≠ 0
  inIntellectScope x := x ≠ 0
  necessaryInNature _ := False
  hasDeterminateExistence _ := False
  attemptsToUndoDetermination _ _ _ := False
  determinesThis c _ _ := c = 0
  constitutesDetermination f _ _ := f = 1
  wouldPrevent _ _ _ := False
  hasInternalObstacle _ := False
  morePowerToExist _ _ := False

theorem infiniteCore : CoreLaws infiniteModes := by
  classical
  have d3 : infiniteModes.D3Text := by
    intro x
    constructor
    · intro z
      rintro ⟨_,_,nx,_⟩
      exact nx z
    · intro h
      apply Classical.byContradiction
      intro nx
      exact h ⟨(0 : Nat),Ne.symm nx,nx,rfl⟩
  constructor
  · intro x
    change x = (0 : Nat) ↔ ¬ x ≠ (0 : Nat)
    simp
  · intro _ _ _ _ _; exact ⟨id,id⟩
  · exact d3
  · intro x
    constructor
    · rintro ⟨_,_,nx,hz⟩
      exact ⟨(0 : Nat),Ne.symm nx,⟨nx,rfl⟩,⟨nx,rfl⟩⟩
    · rintro ⟨_,_,⟨nx,_⟩,_⟩
      exact ⟨(0 : Nat),⟨rfl,rfl⟩,nx,rfl⟩
  · intro x _
    by_cases h : x = (0 : Nat)
    · exact .inl h
    · exact .inr ⟨(0 : Nat),Ne.symm h,h,rfl⟩
  · intro x
    exact (d3 x).mpr
  · exact ⟨fun _ _ _ _ => trivial,fun _ _ h => False.elim (h ⟨(0 : Nat),rfl,rfl⟩)⟩
  · intro _ _ h; exact ⟨h,h⟩
  · intro _ _ h; exact False.elim (h trivial)
  · intro _ _; trivial
  · intro _ h; exact h

theorem infiniteGod : infiniteModes.God (0 : Nat) :=
  ⟨⟨rfl,rfl⟩,⟨id,fun _ _ e => e,fun _ => rfl⟩,fun _ _ => rfl,fun _ _ => trivial⟩

theorem infinitePreI16 : BridgesThroughI15 infiniteModes := by
  constructor
  · intro s x _ aff _
    exact ⟨fun e => aff.1 (e ▸ aff.2),
      aff,aff⟩
  · intro x y sx sy disj _
    exact False.elim (disj ⟨(0 : Nat),sx.1,sy.1⟩)
  · intro c x ne hc
    exact ⟨fun h => ne (hc.trans h.symm),hc⟩
  · intro _ _ h; exact h
  · intro x y _ ne h; exact ⟨y,ne,h,h⟩
  · intro x y _ _ _ _ _ h
    classical
    by_cases hx : x = (0 : Nat)
    · by_cases hy : y = (0 : Nat)
      · exact hx.trans hy.symm
      · have k : infiniteModes.AffectionProfile y .isThisMode y (0 : Nat) :=
          ⟨⟨rfl,rfl⟩,⟨hy,rfl⟩,rfl⟩
        exact False.elim (hy ((hx.symm.trans ((h .isThisMode y (0 : Nat)).mpr k).2.2).symm))
    · have k : infiniteModes.AffectionProfile x .isThisMode x (0 : Nat) :=
        ⟨⟨rfl,rfl⟩,⟨hx,rfl⟩,rfl⟩
      exact ((h .isThisMode x (0 : Nat)).mp k).2.2.symm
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
  · intro x _; exact ⟨(0 : Nat),rfl⟩
  · intro c x sx ne hc
    exact False.elim (ne (hc.trans sx.1.symm))
  · intro c x ne hc
    exact ⟨fun h => ne (hc.trans h.symm),hc⟩
  · intro _ _ _; trivial
  · intro _ _ _ _ _ _ h; exact h.elim
  · intro _ _ _ _ _ _ _ h; exact h.elim
  · intro x y
    classical
    have I {w : Nat} (z : Nat) (ne : w ≠ 0) : infiniteModes.AttrInjection w z := by
      refine ⟨fun a => False.elim (ne a.property),?_⟩
      intro a
      exact False.elim (ne a.property)
    by_cases hx : x = (0 : Nat)
    · by_cases hy : y = (0 : Nat)
      · subst x; subst y; exact .inl ⟨id,fun _ _ e => e⟩
      · exact .inr (I x hy)
    · exact .inl (I y hx)
  · intro _ _ _ h; exact h
  · intro _ _ _ _ _ _ h; exact h.elim
  · exact ⟨(0 : Nat),infiniteGod⟩
  · intro _ _ _ _ h; exact False.elim (h trivial)
  · intro _ _ _ _ h; exact False.elim (h trivial)
  · intro _ h; exact h.elim
  · intro _ _ _ _ _ _ h; exact h.elim
  · intro _ _ _ h; exact h.elim
  · exact ⟨(0 : Nat),trivial⟩
  · intro _ _ _ _ _; trivial
  · intro _ _ _ _ no; exact False.elim (no (fun _ _ => trivial))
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
  · intro _ h; exact ⟨h,h⟩
  · intro _ _ sx _; exact ⟨(0 : Nat),sx.1,sx.1,rfl⟩
  · intro _ _ _ _ aff _; exact ⟨(1 : Nat),aff.2,aff.1,rfl⟩
  · intro x _; exact Iff.rfl


theorem infiniteBridges : BridgeAxioms infiniteModes := by
  refine ⟨infinitePreI16,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro g x hg hx; exact ⟨hg.1.1,hx⟩
  · intro _ _ h; exact h
  · intro g hg
    refine ⟨fun a => Nat.succ (show Nat from a.val),?_,?_⟩
    · intro a b eq
      apply Subtype.ext
      exact Nat.succ.inj eq
    · intro a
      have pos : Nat.succ (show Nat from a.val) ≠ 0 := Nat.succ_ne_zero _
      exact ⟨pos,hg.1.1,pos⟩
  · intro _ _ _ _ h; exact h.1
  · intro _ _ _ _ h; exact h.elim
  · intro _ hg _ _; exact hg.1.1
  · intro _ _ _ same notPerf; exact False.elim (notPerf same)
  · intro _ sx _ _; exact sx.1
  · intro _ hx; exact ⟨hx,hx⟩
  · intro _ _ hg _ ne; exact fun h => ne (h.trans hg.1.1.symm)
  · intro _ _ _ _ _ _; trivial
  · intro _ _ _ _ _ _ _ _; trivial
  · intro _ _ _ _; rfl
  · intro _ _ _ _ _ _; rfl
  · intro _ _ _ _ _ _; trivial
  · intro _ _ _ _ _ _; trivial
  · intro _ _ _ _ _ _; exact Iff.rfl
  · intro _ _ _ _ _ _ _ _ _ _; trivial
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  · intro _ _ _ _ _ h; exact h.elim
  · intro _ _ _ _ _ _ _ _ _ _; trivial
  · intro _ _ _ _ _ _ _ _ _ _ _; trivial
  · intro _ _ _ _; trivial
  · intro _ _ hg hm _ _ _
    obtain ⟨_,_,notZero,_⟩ := hm
    exact ⟨(1 : Nat),hg.1.1,notZero,rfl⟩
  · intro g a x _ _ _ assigned _
    classical
    by_cases first : x = (1 : Nat)
    · exact .inl first
    · right
      have ne : (1 : Nat) ≠ 0 := by decide
      exact ⟨(1 : Nat),⟨ne,assigned.2⟩,
        ⟨fun _ ⟨_,_,falseKind,_⟩ => falseKind,fun _ _ _ => trivial,fun _ _ => trivial⟩,
        rfl,assigned.1,first⟩
  · intro _ _ _ _
    apply Subrelation.wf (r := fun m n : Nat => m < n) ?_ Nat.lt_wfRel.wf
    intro m n h
    have first : m = (1 : Nat) := h.2.2.1
    have notZero : n ≠ (0 : Nat) := h.2.2.2.1
    have notOne : n ≠ (1 : Nat) := h.2.2.2.2
    omega
  · intro _ _ _ _ _ _ _ h1 h2
    exact False.elim (h1.2.2 h2.1)
  · intro _ h; exact ⟨h,h⟩
  · intro _ h; exact h.elim
  · intro _ _ _; exact ⟨(0 : Nat),rfl⟩
  · intro _ _ h; exact h
  · intro _ _ h; exact h
  · intro _ _ hg _ notCause; exact False.elim (notCause hg.1.1)
  · intro _ _ hg _ _; exact hg.1.1
  · intro _ _ hg aff; exact ⟨(1 : Nat),hg.1.1,⟨aff.1,rfl⟩,⟨aff.1,rfl⟩⟩
  · intro _ _ _ _ hg _ _
    exact ⟨(1 : Nat),trivial,fun eq => (by decide : (1 : Nat) ≠ 0) (eq.trans hg.1.1),rfl,rfl⟩
  · intro _ _ _ _ hg _ _ _ _; exact hg.1.1
  · intro _ _ _ _ _ _ h; exact ⟨h,h⟩
  · intro _ _ _ finite _; exact finite.2.1.elim
  · intro _ _ _ _ _ _ _ _ _ _ finite _ _; exact finite.2.1.elim
  · intro _ _ _ _ _ _ finite _ _ _; exact finite.2.1.elim
  · intro _ _ hg _ ne _; exact ⟨hg.1.1,fun zero => ne (zero.trans hg.1.1.symm)⟩
  · intro _ _ _ _ _ _ _ _ _ _; exact Iff.rfl
  · intro _ _ _ _; trivial
  · intro _ _; trivial
  · intro _ _ _ _ _ _; trivial
  · intro x _ act
    have nx : x ≠ (0 : Nat) := by
      rcases act with a | a | a | a
      · exact fun e => (by decide : (0 : Nat) ≠ 1) (e.symm.trans a)
      · exact fun e => (by decide : (0 : Nat) ≠ 2) (e.symm.trans a)
      · exact fun e => (by decide : (0 : Nat) ≠ 3) (e.symm.trans a)
      · exact fun e => (by decide : (0 : Nat) ≠ 4) (e.symm.trans a)
    exact ⟨(0 : Nat),⟨rfl,rfl⟩,nx,rfl⟩
  · intro _ _ hg _ _ mode _
    obtain ⟨_,_,nx,_⟩ := mode
    exact ⟨(1 : Nat),hg.1.1,rfl,nx,rfl⟩
  · intro _ _ _; right
    exact ⟨fun _ ⟨_,_,h,_⟩ => h,fun _ _ _ => trivial,fun _ _ => trivial⟩
  · intro _ _ _ a _; exact a.2
  · intro _ _ _ _ hg _ _ _ _; exact ⟨hg.1.1,hg.1.1⟩
  · intro _ _ _ different cause _ own; exact different (cause.trans own.symm)
  · intro _ _ _ _ _ _ _ bad; exact False.elim (bad trivial)
  · intro g p q _ all
    cases p <;> cases q
    · rfl
    · exact False.elim (Bool.noConfusion ((all (0 : Nat)).mp rfl))
    · exact False.elim (Bool.noConfusion ((all (0 : Nat)).mpr rfl))
    · rfl
  · intro g xGod _ x
    constructor
    · intro _
      classical
      by_cases h : x = (0 : Nat)
      · exact .inl (h.trans xGod.1.1.symm)
      · exact .inr ⟨h,xGod.1.1⟩
    · intro _; rfl
  · intro g xGod _ x
    constructor
    · intro _
      classical
      by_cases h : x = (0 : Nat)
      · exact .inl (h.trans xGod.1.1.symm)
      · exact .inr ⟨h,xGod.1.1,h⟩
    · intro _; rfl
  · intro _ _ _ _; rfl
  · intro _ _ _ _ _ _ _; trivial
  · intro _ _ _ hg aff _ _; exact ⟨aff.1,hg.1.1,rfl⟩
  · intro _ x _ hp _; exact ⟨Nat.succ x,hp.1,rfl⟩
  · intro _ _ _ h; exact h
  · intro _ _; exact ⟨(0 : Nat),rfl⟩
  · intro k x size ⟨y,z,hy,hz,ne⟩ count _
    exact False.elim (ne ((hy.2.resolve_right id).trans (hz.2.resolve_right id).symm))
  · intro _ _ _ _ _ h; exact h
  · intro _ _ _ _ h; exact h.2.elim
  · intro _ _ _ _ _; trivial
  · intro _ _ _ _ _ _ _ _; trivial
  · intro _ _ _ _ _ _ _; exact ⟨trivial,trivial⟩
  · intro _ _ _ _ div; exact div.2.2.2.1.elim
  · intro _ _ _ _ div; exact div.2.2.2.1.elim
  · intro _ _ _ h; exact h.elim False.elim False.elim
  · intro _ _ ne _ h; exact ne h
  · intro _ _ ne _ h; exact ne h
  · intro _ _ h; exact h.elim
  · intro _ h; exact h
  · intro _ _ _ h; exact h
  · intro _ _ _ _ h _ _; exact h.elim False.elim False.elim
  · intro _ _ _ _ h _; exact h.elim False.elim False.elim
  · intro _ _ _ _ _ _ _; trivial
  · intro _ sx poss; exact False.elim (poss sx.1)

def infiniteExtended : ExtendedModel := ⟨⟨infiniteModes,infiniteCore⟩,infiniteBridges⟩

theorem jointI16Fragment :
    ∃ S : ExtendedModel.{0}, ∃ g : S.val.val.Thing, S.val.val.God g ∧
      S.val.val.ExistsNecessarily g ∧
      ∃ f : Nat → S.val.val.Thing,
        (∀ m n, f m = f n → m = n) ∧
        ∀ n, f n ≠ g ∧ S.val.val.Exists (f n) ∧ S.val.val.Mode (f n) ∧
          S.val.val.inIntellectScope (f n) ∧ S.val.val.followsFromNature g (f n) := by
  refine ⟨infiniteExtended,(0 : Nat),infiniteGod,fun _ _ => trivial,
    (fun n => n + 1),fun _ _ e => Nat.succ.inj e,?_⟩
  intro n
  have ne : n + 1 ≠ 0 := Nat.succ_ne_zero _
  exact ⟨ne,trivial,⟨(0 : Nat),⟨rfl,rfl⟩,ne,rfl⟩,ne,rfl,ne⟩

#print axioms jointI16Fragment
end EthicaPartI.Audit
