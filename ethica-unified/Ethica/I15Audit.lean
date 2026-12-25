import Ethica.I14c2I15

namespace EthicaPartI.Audit

/-- One God and two modes, with D5 existentially witnessed by the other
    mode rather than by the bearer in isAffectionOf. -/
def disagreementOnBearer : EthicaPartI where
  Thing := Fin 3
  Attribute := Nat
  Kind := Unit
  Case := Unit
  Time := Unit
  Operation := Unit
  Idea := Unit
  DefinitionCase := Unit
  Aspect := Bool
  sameDivineOrder _ _ := True
  isVolition _ := False
  isDesire _ := False
  isLove _ := False
  thoughtAttribute _ := False
  actualIntellect _ := False
  ideaInIntellect _ _ := True
  ideaUnderAttribute _ _ := True
  actualCase := ()
  isCase _ := True
  existsIn _ _ := True
  existsAtTime _ _ _ := True
  inItself x := x = 0
  inThing x y := x ≠ 0 ∧ y ≠ 0
  conceivedAsSubstance x := x = 0
  conceivedThroughSelf x := x = 0
  through x y := x ≠ 0 ∧ y ≠ 0
  sharesFeature _ _ := True
  isAffectionOf x s := x ≠ 0 ∧ s = 0
  isAttributeOf _ x := x = 0
  attributeNeeds _ _ := False
  expressesInfEternalEssence _ _ := True
  expressesEssenceWithoutNegation _ := True
  essenceInvolvesDuration _ := False
  ultimateConserves _ _ := False
  expressesAttributeDeterminately _ _ := False
  essenceInvolvesExistence x := x = 0
  conceivableNonexistence x := x ≠ 0
  sameNatureInKind _ _ _ := False
  canLimit _ _ _ := False
  moreReality _ _ := False
  isPositive _ := False
  properPartOf _ _ := False
  divisionConceivedThrough _ _ := False
  samePartMagnitude _ _ := False
  sharesWholeNature _ _ := False
  physicalBody _ := False
  thought _ := False
  inView _ _ := False
  ownNatureSufficesForExistence _ := False
  selfAloneDeterminesAction _ := False
  externallyFixesExistence _ _ := False
  incitesAction c x := c = x
  isNaturePerfectionOf c x := c = x
  externallyFixesOperation _ _ := False
  admissibleDefinitionReading _ := True
  ownDefinitionHolds _ _ := True
  existsInDefinitionReading _ _ := False
  attributeDefinitionHolds _ _ _ := True
  attributeExistsInReading _ _ _ := False
  powerAspect _ := false
  aspectIncludesThing _ _ _ := False
  conceivedInPowerOf _ _ := False
  expressesAspectDeterminately _ _ _ := False
  followsFromFiniteNature _ _ := False
  essenceAspect _ := false
  existenceAspect _ := true
  constitutiveGround _ _ := false
  aspectTrueInReading _ _ _ := True
  aspectTrueInCase _ _ _ := True
  attributeExpressedInCase _ _ _ := True
  attributeHoldsAtTime _ _ _ _ := True
  attributeHeldInView _ _ _ := True
  modificationHeldInView _ _ _ := True
  viewConstitutesEffect _ _ _ := True
  viewRelativeToLimiter _ _ _ := False
  causes _ _ := False
  operative _ _ _ := False
  obtains _ _ := False
  produces _ _ := False
  dependsForKnowledge _ _ := False
  includesInKnowledge _ _ := False
  isTrueIdea _ := True
  ideatum _ := .existence 0
  agreesWith _ _ := True
  representsAttribute _ _ := False
  ofAttribute _ _ := False
  followsDirectFromAttribute _ _ := False
  followsUnderModification _ _ _ := False
  definitionalConsequence _ _ := False
  followsFromNature _ _ := False
  inIntellectScope _ := False
  necessaryInNature _ := False
  hasDeterminateExistence _ := False
  attemptsToUndoDetermination _ _ _ := False
  determinesThis _ _ _ := False
  constitutesDetermination _ _ _ := False
  wouldPrevent _ _ _ := False
  hasInternalObstacle _ := False
  morePowerToExist _ _ := False

private theorem otherMode (x : Fin 3) : ∃ y : Fin 3, y ≠ x ∧ y ≠ 0 := by
  by_cases h : x = 1
  · subst x; exact ⟨2,by decide,by decide⟩
  · exact ⟨1,Ne.symm h,by decide⟩

private theorem coreD3OnDisagreement : disagreementOnBearer.D3Text := by
  classical
  intro x
  constructor
  · intro hx
    rintro ⟨_,_,h⟩
    exact h.1 hx
  · intro none
    apply Classical.byContradiction
    intro nx
    obtain ⟨y,ne,ny⟩ := otherMode x
    exact none ⟨y,ne,nx,ny⟩

def disagreementCore : CoreModel := ⟨disagreementOnBearer,by
  constructor
  · intro x
    change x = (0 : Fin 3) ↔ ¬ x ≠ (0 : Fin 3)
    classical
    simp
  · intro _ _ _ h; exact h.elim
  · exact coreD3OnDisagreement
  · intro x
    constructor
    · rintro ⟨_,_,nx,_⟩
      obtain ⟨y,ne,ny⟩ := otherMode x
      exact ⟨y,ne,⟨nx,ny⟩,⟨nx,ny⟩⟩
    · rintro ⟨_,_,h,_⟩
      exact ⟨(0 : Fin 3),⟨rfl,rfl⟩,h.1,rfl⟩
  · intro x _
    classical
    by_cases h : x = (0 : Fin 3)
    · exact .inl h
    · obtain ⟨y,ne,ny⟩ := otherMode x
      exact .inr ⟨y,ne,h,ny⟩
  · exact fun x => (coreD3OnDisagreement x).mpr
  · exact ⟨fun _ _ _ h => h.1,fun _ _ _ h => h⟩
  · intro _ _ h; exact h.elim
  · intro _ _ h; exact False.elim (h trivial)
  · intro _ _; trivial
  · intro _ h; exact h⟩

theorem i15ParticularModeBearerGap :
    ∃ S : CoreModel.{0}, S.val.I14Statement ∧ ¬ S.val.I15Statement := by
  let S := disagreementCore
  have god : S.val.God (0 : Fin 3) :=
    ⟨⟨rfl,rfl⟩,⟨id,fun _ _ h => h,fun _ => rfl⟩,fun _ _ => rfl,fun _ _ => trivial⟩
  refine ⟨S,⟨(0 : Fin 3),god,trivial,fun _ _ subst => subst.1,fun _ h => h⟩,?_⟩
  rintro ⟨g,hg,_,being,_⟩
  have eg : g = (0 : Fin 3) := hg.1.1
  have inGod := (being (1 : Fin 3) trivial).1
  subst g
  rcases inGod with self | inOther
  · exact (by decide : (1 : Fin 3) ≠ 0) self.1
  · exact inOther.2 rfl

#print axioms i15ParticularModeBearerGap
end EthicaPartI.Audit
