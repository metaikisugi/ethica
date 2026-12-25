import Ethica.I28Proof
import Ethica.I16Model

namespace EthicaPartI.Audit

private def mixedLocalCause {O : Type} (c : Nat) : EthicaTarget Nat O → Prop
  | .existence x => 3 ≤ x ∧ (c = x + 1 ∨ (x = 4 ∧ 6 ≤ c ∧ c ≤ 9))
  | .operation x _ =>
      (3 ≤ x ∧ c = x + 1) ∨ (x = 4 ∧ (c = 4 ∨ c = 8 ∨ c = 9))
  | _ => False

def mixedWithOperation (O : Type) : EthicaPartI where
  Thing := Nat
  Attribute := Nat
  Kind := Unit
  Case := Bool
  Time := Bool
  Operation := O
  Idea := Unit
  DefinitionCase := Unit
  Aspect := Bool
  sameDivineOrder _ _ := True
  isVolition x := x = 2
  isDesire x := x = 3
  isLove x := x = 4
  thoughtAttribute a := a = 1
  actualIntellect x := x = 1
  isMotion x := x = 3
  isRest x := x = 4
  ideaInIntellect _ _ := True
  ideaUnderAttribute _ _ := True
  actualCase := false
  isCase _ := True
  existsIn _ _ := True
  existsAtTime _ t x := x < 3 ∨ t = false
  inItself x := x = 0
  inThing x y := x ≠ 0 ∧ y = 0
  conceivedAsSubstance x := x = 0
  conceivedThroughSelf x := x = 0
  through x y := (x ≠ 0 ∧ y = 0) ∨ (3 ≤ x ∧ (y = x + 1 ∨ (x = 4 ∧ 6 ≤ y ∧ y ≤ 9)))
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
  sameNatureInKind _ y x := 3 ≤ x ∧ 3 ≤ y
  canLimit _ y x := 3 ≤ x ∧ y = x + 1
  moreReality _ _ := False
  isPositive x := x = 1
  properPartOf _ _ := False
  divisionConceivedThrough _ _ := False
  samePartMagnitude _ _ := False
  sharesWholeNature _ _ := False
  physicalBody _ := True
  thought x := x = 0
  inView v x := match v with
    | .imagined => x = 3
    | .intellectual => x = 0
  viewedPartOf v p x := v = .imagined ∧ x = 3 ∧ (p = 4 ∨ p = 5)
  waterAsMode x := x = 3
  objectiveEssenceInFacility d x := d = 0 ∧ x ≠ 0
  isConstitutiveIntellect g d := g = 0 ∧ d = g
  isConstitutiveVolition g d := g = 0 ∧ d = g
  sameEssenceInComparison x y := x = y ∨ (x ≠ 0 ∧ y ≠ 0)
  ownNatureSufficesForExistence x := x = 0
  selfAloneDeterminesAction x := x = 0
  externallyFixesExistence c x := 3 ≤ x ∧ c = x + 1
  incitesAction c x := c = x
  isNaturePerfectionOf c x := c = x
  externallyFixesOperation c x := 3 ≤ x ∧ c = x + 1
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
  causes c t := c = 0 ∨ mixedLocalCause c t
  operative _ c _ := c = 0
  obtains _ _ := True
  produces c x := c = 0 ∧ x ≠ 0
  dependsForKnowledge t c := c = 0 ∨ mixedLocalCause c t
  includesInKnowledge t c := c = 0 ∨ mixedLocalCause c t
  isTrueIdea _ := True
  ideatum _ := .existence 0
  agreesWith _ _ := True
  representsAttribute x a := x = 0 ∧ a = 0
  ofAttribute x a := x ≠ 0 ∧ a = 1
  followsDirectFromAttribute _ x := x = 1
  followsUnderModification _ m x := (m = 1 ∧ x = 2) ∨ (3 ≤ x ∧ m = x + 1)
  definitionalConsequence g x := g = 0 ∧ x ≠ 0
  followsFromNature g x := g = 0 ∧ x ≠ 0
  inIntellectScope x := x ≠ 0
  necessaryInNature _ := False
  hasDeterminateExistence x := 3 ≤ x
  attemptsToUndoDetermination _ _ _ := False
  determinesThis c x _ := c = 0 ∨ (3 ≤ x ∧ c = x + 1)
  constitutesDetermination f _ _ := f = 1
  wouldPrevent _ _ _ := False
  hasInternalObstacle _ := False
  morePowerToExist _ _ := False
  explainsKindMultiplicity c _ a _ := c = 0 ∧ 3 ≤ a

variable {O : Type}

theorem mixedCoreAt : CoreLaws (mixedWithOperation O) := by
  classical
  have d3 : (mixedWithOperation O).D3Text := by
    intro x
    constructor
    · intro z
      rintro ⟨_,_,h | h⟩
      · exact h.1 z
      · have hz : (show Nat from x) = 0 := z
        have hx : 3 ≤ (show Nat from x) := h.1
        omega
    · intro h
      apply Classical.byContradiction
      intro nx
      exact h ⟨(0 : Nat),Ne.symm nx,.inl ⟨nx,rfl⟩⟩
  constructor
  · intro x
    change x = (0 : Nat) ↔ ¬ x ≠ (0 : Nat)
    simp
  · intro k b t _ ht
    change t = (0 : Nat) at ht
    subst t
    constructor
    · intro h; have h0 := h.1; change 3 ≤ (0 : Nat) at h0; omega
    · intro h; have h0 := h.2; change (0 : Nat) = (show Nat from b) + 1 at h0; omega
  · exact d3
  · intro x
    constructor
    · rintro ⟨_,_,nx,hz⟩
      exact ⟨(0 : Nat),Ne.symm nx,⟨nx,rfl⟩,.inl ⟨nx,rfl⟩⟩
    · rintro ⟨_,_,⟨nx,_⟩,_⟩
      exact ⟨(0 : Nat),⟨rfl,rfl⟩,nx,rfl⟩
  · intro x _
    by_cases h : x = (0 : Nat)
    · exact .inl h
    · exact .inr ⟨(0 : Nat),Ne.symm h,h,rfl⟩
  · intro x
    exact (d3 x).mpr
  · exact ⟨fun _ _ _ _ => trivial,fun _ _ h => False.elim (h ⟨(0 : Nat),.inl rfl,rfl⟩)⟩
  · intro _ _ h; exact ⟨h,h⟩
  · intro _ _ h; exact False.elim (h trivial)
  · intro _ _; trivial
  · intro _ h; exact h

theorem mixedGodAt : (mixedWithOperation O).God (0 : Nat) :=
  ⟨⟨rfl,rfl⟩,⟨id,fun _ _ e => e,fun _ => rfl⟩,fun _ _ => rfl,fun _ _ => trivial⟩

theorem mixedPreI16At : BridgesThroughI15 (mixedWithOperation O) := by
  constructor
  · intro s x _ aff _
    exact ⟨fun e => aff.1 (e ▸ aff.2),
      aff,.inl aff⟩
  · intro x y sx sy disj _
    exact False.elim (disj ⟨(0 : Nat),sx.1,sy.1⟩)
  · intro c x ne hc
    rcases hc with h | h
    · exact .inl ⟨fun e => ne (h.trans e.symm),h⟩
    · exact .inr h
  · intro _ _ h; exact h
  · intro x y _ ne h; exact ⟨y,ne,h,.inl h⟩
  · intro x y _ _ _ _ _ h
    classical
    by_cases hx : x = (0 : Nat)
    · by_cases hy : y = (0 : Nat)
      · exact hx.trans hy.symm
      · have k : (mixedWithOperation O).AffectionProfile y .isThisMode y (0 : Nat) :=
          ⟨⟨rfl,rfl⟩,⟨hy,rfl⟩,rfl⟩
        exact False.elim (hy ((hx.symm.trans ((h .isThisMode y (0 : Nat)).mpr k).2.2).symm))
    · have k : (mixedWithOperation O).AffectionProfile x .isThisMode x (0 : Nat) :=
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
  · intro c x h; exact .inl h.1
  · intro x _; exact ⟨(0 : Nat),.inl rfl⟩
  · intro c x sx ne hc
    rcases hc with h | h
    · exact False.elim (ne (h.trans sx.1.symm))
    · have hz : (show Nat from x) = 0 := sx.1
      have hx : 3 ≤ (show Nat from x) := h.1
      omega
  · intro c x ne hc
    rcases hc with h | h
    · exact .inl ⟨fun e => ne (h.trans e.symm),h⟩
    · exact .inr h
  · intro _ _ _; trivial
  · intro _ x _ sx _ k _
    have hz : (show Nat from x) = 0 := sx.1
    have hx : 3 ≤ (show Nat from x) := k.1
    omega
  · intro _ x _ sx _ _ k _
    have hz : (show Nat from x) = 0 := sx.1
    have hx : 3 ≤ (show Nat from x) := k.1
    omega
  · intro x y
    classical
    have I {w : Nat} (z : Nat) (ne : w ≠ 0) : (mixedWithOperation O).AttrInjection w z := by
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
  · exact ⟨(0 : Nat),mixedGodAt⟩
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
  · intro x sx
    have z : x = (0 : Nat) := sx.1
    subst x
    exact ⟨fun _ => rfl,fun _ => .inl rfl⟩


private theorem finiteMixedAt [Inhabited O] (x : Nat) (hx : 3 ≤ x) :
    (mixedWithOperation O).FiniteDeterminate x :=
  ⟨trivial,hx,(),x+1,Nat.succ_ne_self x,⟨hx,by omega⟩,hx,rfl⟩

private theorem stableMixedAt (x : Nat) (hx : x < 3) :
    (mixedWithOperation O).StableInfiniteEffect x := by
  refine ⟨?_,fun _ _ _ => .inl hx,fun _ _ => trivial⟩
  rintro _ ⟨_,_,h,_⟩
  exact Nat.not_le_of_lt hx h.1

private theorem stableMixedBoundAt [Inhabited O] {x : Nat} (h : (mixedWithOperation O).StableInfiniteEffect x) :
    x < 3 := by
  by_cases hlt : x < 3
  · exact hlt
  · obtain ⟨k,hk⟩ := (finiteMixedAt (O := O) x (by omega)).2.2
    exact (h.1 k hk).elim

private theorem secondUnderThree (x : Nat) (upper : x < 3) (nz : x ≠ 0) (first : x ≠ 1) :
    x = 2 := by omega

theorem mixedBridgesAt [Inhabited O] : BridgeAxioms (mixedWithOperation O) := by
  refine ⟨mixedPreI16At,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · intro _ _ _ _ h; exact .inl h.1
  · intro g _ hg _ h
    have gz : (show Nat from g) = 0 := hg.1.1
    have g3 : 3 ≤ (show Nat from g) := h.1
    omega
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
  · intro _ _ b x _ _ _ _ edge stable _ _ lim
    have hx : 3 ≤ (show Nat from x) := lim.1
    cases b with
    | none =>
      have xc : (show Nat from x) = 1 := edge
      omega
    | some m =>
      have hm := stableMixedBoundAt (O := O) (stable m rfl)
      rcases edge.2 with h | h
      · have xc : (show Nat from x) = 2 := h.2
        omega
      · have hm1 : (show Nat from m) = (show Nat from x) + 1 := h.2
        omega
  · intro _ _ _ _ _ h; exact h.elim
  · intro _ _ _ _ _ _ _ _ _ _; trivial
  · intro g a b x hg ha edge w hw t htime
    cases b with
    | none =>
      have x1 : x = (1 : Nat) := edge
      exact .inl (x1.symm ▸ (by decide : (1 : Nat) < 3))
    | some m =>
      rcases edge.2 with h | h
      · have x2 : x = (2 : Nat) := h.2
        exact .inl (x2.symm ▸ (by decide : (2 : Nat) < 3))
      · have mx : m = Nat.succ x := h.2
        have x3 : Nat.le 3 x := h.1
        rcases htime.2 with hlt | t0
        · have m3 : Nat.lt m 3 := hlt
          omega
        · exact .inr t0
  · intro _ _ _ _; trivial
  · intro _ _ hg hm _ _ _
    obtain ⟨_,_,notZero,_⟩ := hm
    exact ⟨(1 : Nat),hg.1.1,notZero,rfl⟩
  · intro _ a x _ _ _ assigned stable
    have upper : Nat.lt x 3 := stableMixedBoundAt (O := O) stable
    have nz : x ≠ (0 : Nat) := assigned.1
    by_cases first : x = (1 : Nat)
    · exact .inl first
    · have second : x = (2 : Nat) := secondUnderThree x upper nz first
      exact .inr ⟨(1 : Nat),⟨by decide,assigned.2⟩,stableMixedAt 1 (by decide),.inl ⟨rfl,second⟩⟩
  · intro _ _ _ _
    apply Subrelation.wf (r := fun m n : Nat => m < n) ?_ Nat.lt_wfRel.wf
    intro m n h
    have stable := h.2.1
    rcases h.2.2 with h | h
    · have hm : m = 1 := h.1
      have hn : n = 2 := h.2
      omega
    · have upper := stableMixedBoundAt (O := O) stable
      have lower : 3 ≤ n := h.1
      omega
  · intro a r p x _ ps _ e1 e2
    have upper := stableMixedBoundAt (O := O) ps
    rcases e1 with h1 | h1
    · have two : (show Nat from p) = 2 := h1.2
      rcases e2 with h2 | h2
      · have one : (show Nat from p) = 1 := h2.1
        omega
      · have step : (show Nat from p) = (show Nat from x) + 1 := h2.2
        have lower : 3 ≤ (show Nat from x) := h2.1
        omega
    · have lower : 3 ≤ (show Nat from p) := h1.1
      omega
  · intro _ h; exact ⟨h,h⟩
  · intro _ h; exact h.elim
  · intro _ _ _; exact ⟨(0 : Nat),rfl⟩
  · intro _ _ h; exact h
  · intro _ _ h; exact .inl h
  · intro _ _ hg _ notCause; exact False.elim (notCause (.inl hg.1.1))
  · intro _ _ hg _ _; exact .inl hg.1.1
  · intro _ _ hg aff; exact ⟨(1 : Nat),hg.1.1,⟨aff.1,rfl⟩,⟨aff.1,rfl⟩⟩
  · intro _ _ _ _ hg _ _
    exact ⟨(1 : Nat),trivial,fun eq => (by decide : (1 : Nat) ≠ 0) (eq.trans hg.1.1),rfl,rfl⟩
  · intro _ _ _ _ hg _ _ _ _; exact .inl hg.1.1
  · intro _ _ _ _ hg _ _; exact ⟨.inl hg.1.1,hg.1.1⟩
  · intro g x hg finite _
    have hx : 3 ≤ (show Nat from x) := finite.2.1
    exact ⟨hg.1.1,Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hx)⟩
  · intro g w a x o hg hw ha aff xa finite _ _
    have hx : 3 ≤ (show Nat from x) := finite.2.1
    refine .inr ⟨(show Nat from x)+1,⟨by omega,xa.2⟩,.inr ⟨hx,rfl⟩,.inr ?_⟩
    exact finiteMixedAt (O := O) _ (by omega)
  · intro a w p x o _ pf xf _ e
    have xp : 3 ≤ (show Nat from x) := xf.2.1
    rcases e with bad | e
    · have x2 : (show Nat from x) = 2 := bad.2
      omega
    · have step : p = Nat.succ x := e.2
      exact ⟨step.symm ▸ Nat.succ_ne_self x,.inr ⟨e.1,.inl e.2⟩,.inr e,(show O from default),trivial⟩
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
  · intro x _ v
    have x2 : x = (2 : Nat) := v
    exact .inr (x2.symm ▸ stableMixedAt (O := O) 2 (by decide))
  · intro _ _ _ a _; exact a.2
  · intro _ _ _ _ hg _ _ _ _; exact ⟨.inl hg.1.1,.inl hg.1.1⟩
  · intro c x _ different cause _ own
    rcases cause with h | h
    · exact different (h.trans own.symm)
    · have n : 3 ≤ (show Nat from x) := h.1
      have z : (show Nat from x) = 0 := own
      omega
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
      · exact .inr ⟨h,.inl xGod.1.1⟩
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
  · intro _ _; exact ⟨(0 : Nat),.inl rfl⟩
  · intro k x size ⟨y,z,hy,hz,ne⟩ count _
    have above : Nat.le 3 x := by
      rcases hy.2 with h | h
      · rcases hz.2 with h' | h'
        · exact (ne (h.trans h'.symm)).elim
        · exact h'.1
      · exact h.1
    exact ⟨(0 : Nat),count,rfl,above⟩
  · intro _ _ _ _ _ h; exact h
  · intro c k x size h _ y hy
    have yt : Nat.le 3 y := by
      rcases hy.2 with e | dy
      · exact e.symm ▸ h.2.2
      · exact dy.2
    have cz : c = (0 : Nat) := h.2.1
    exact ⟨fun eq => (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) yt))
      (eq.symm.trans cz),.inl cz⟩
  · intro _ _ _ _ _; trivial
  · intro _ _ _ _ _ _ _ _; trivial
  · intro _ _ _ _ _ _ _; exact ⟨trivial,trivial⟩
  · intro _ _ _ _ div; exact div.2.2.2.1.elim
  · intro _ _ _ _ div; exact div.2.2.2.1.elim
  · intro _ _ _ h; exact h.elim And.right And.right
  · intro c x ne cause same
    rcases same with eq | nz
    · exact ne eq
    · rcases cause with zero | impossible
      · exact nz.1 zero
      · exact impossible
  · intro _ _ ne _ h; exact ne h
  · intro _ _ h; exact h.elim
  · intro _ h; exact h
  · intro _ _ _ h; exact h
  · intro g d x hg fac _ mode
    obtain ⟨_,_,nx,_⟩ := mode
    have dg : d = g := fac.elim And.right And.right
    exact ⟨dg.trans hg.1.1,nx⟩
  · intro _ _ _ _ _ h; exact .inl h.1
  · intro _ _ _ _ _ _ _; trivial
  · intro _ sx poss; exact False.elim (poss sx.1)

abbrev finiteAndInfinite : EthicaPartI := mixedWithOperation Unit

theorem mixedCore : CoreLaws finiteAndInfinite := mixedCoreAt
theorem mixedGod : finiteAndInfinite.God (0 : Nat) := mixedGodAt
theorem mixedPreI16 : BridgesThroughI15 finiteAndInfinite := mixedPreI16At
theorem mixedBridges : BridgeAxioms finiteAndInfinite := mixedBridgesAt
private theorem finiteMixed (x : Nat) (hx : 3 ≤ x) :
    finiteAndInfinite.FiniteDeterminate x := finiteMixedAt x hx

def mixedExtended : ExtendedModel := ⟨⟨finiteAndInfinite,mixedCore⟩,mixedBridges⟩


/-- The mixed model does not merely make I.28's antecedent false. The
    chain yielded by I.28 from 3 is forced to be 3,4,5,... . -/
theorem mixedI28Chain :
    ∃ chain : Nat → finiteAndInfinite.FiniteOperativeState false,
      ∀ i, (chain i).val.1 = i + 3 := by
  let start : finiteAndInfinite.FiniteOperativeState false :=
    ⟨((3 : Nat),()),finiteMixed 3 (by decide),trivial⟩
  obtain ⟨chain,hstart,hprev⟩ := Extended.I28 mixedExtended false trivial start
  refine ⟨chain,?_⟩
  intro i
  induction i with
  | zero => exact congrArg (fun z : finiteAndInfinite.FiniteOperativeState false => z.val.1) hstart
  | succ i ih =>
    have next : 3 ≤ (show Nat from (chain (i+1)).val.1) := (chain (i+1)).property.1.2.1
    rcases (hprev i).2.2 with hz | hstep
    · have bad : ¬ 3 ≤ (0 : Nat) := by decide
      exact (bad (hz ▸ next)).elim
    · exact hstep.2.trans (by rw [ih])

theorem mixedModelHasActualGodAndBothTiers :
    mixedExtended.val.val.God (0 : Nat) ∧ mixedExtended.val.val.Exists (0 : Nat) ∧
    mixedExtended.val.val.Mode (1 : Nat) ∧
      mixedExtended.val.val.followsDirectFromAttribute (1 : Nat) (1 : Nat) ∧
    mixedExtended.val.val.Mode (2 : Nat) ∧
      mixedExtended.val.val.followsUnderModification (1 : Nat) (1 : Nat) (2 : Nat) ∧
    mixedExtended.val.val.Mode (3 : Nat) ∧ mixedExtended.val.val.FiniteDeterminate (3 : Nat) := by
  have mode (n : Nat) (h : n ≠ 0) : finiteAndInfinite.Mode n :=
    ⟨(0 : Nat),⟨rfl,rfl⟩,h,rfl⟩
  exact ⟨mixedGod,trivial,mode 1 (by decide),rfl,mode 2 (by decide),.inl ⟨rfl,rfl⟩,
    mode 3 (by decide),finiteMixed 3 (by decide)⟩

theorem finiteModeHasAbsentTime (x : Nat) (h : 3 ≤ x) :
    finiteAndInfinite.existsAtTime false false x ∧
    ¬ finiteAndInfinite.existsAtTime false true x :=
  ⟨.inr rfl, fun hbad => hbad.elim (Nat.not_lt_of_ge h) Bool.noConfusion⟩

#print axioms mixedBridges
#print axioms mixedI28Chain
#print axioms mixedModelHasActualGodAndBothTiers

end EthicaPartI.Audit
