import Ethica.Statements
namespace EthicaPartI.Audit

/- One interpretation of the SINGLE signature. The six early
   claims tested below are not six separately invented vocabularies. -/
def blank : EthicaPartI where
  Thing := Bool
  Attribute := Bool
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
  inItself _ := True
  inThing _ _ := False
  conceivedAsSubstance _ := False
  conceivedThroughSelf _ := True
  through _ _ := False
  sharesFeature _ _ := True
  isAffectionOf _ _ := False
  isAttributeOf a x := a = x
  attributeNeeds _ _ := False
  expressesInfEternalEssence _ _ := False
  expressesEssenceWithoutNegation _ := True
  essenceInvolvesDuration _ := False
  ultimateConserves _ _ := False
  expressesAttributeDeterminately _ _ := False
  essenceInvolvesExistence _ := False
  conceivableNonexistence _ := True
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
  ideatum _ := .existence false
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

theorem allCoreInBlank : CoreLaws blank := by
  constructor
  · intro _; exact ⟨fun f => False.elim f, fun n => n trivial⟩
  · intro _ _ _ h; exact False.elim h
  · intro _; exact ⟨fun _ ⟨_,_,h⟩ => h,fun _ => trivial⟩
  · intro _; exact ⟨fun ⟨_,_,h⟩ => False.elim h,fun ⟨_,_,h,_⟩ => False.elim h⟩
  · intro _ _; exact .inl trivial
  · intro _ _; trivial
  · exact ⟨fun _ _ _ h => h.1,fun _ _ _ f => f⟩
  · intro _ _ h; exact ⟨h,h⟩
  · intro _ _ h; exact False.elim (h trivial)
  · intro _ _; trivial
  · intro _ _ f; exact f

def coreWitness : CoreModel := ⟨blank,allCoreInBlank⟩

theorem distinctActualSubstancesInBlank :
    ∃ x y : blank.Thing, x ≠ y ∧ blank.Exists x ∧ blank.Exists y ∧
      blank.Substance x ∧ blank.Substance y :=
  ⟨false,true,Bool.noConfusion,trivial,trivial,⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩

theorem i02NotCoreValid : ∃ S : CoreModel.{0}, ¬ S.val.I02Statement := by
  refine ⟨coreWitness,?_⟩
  intro h
  have disjoint : blank.DisjointAttributes false true := by
    rintro ⟨a,ha,hb⟩
    exact Bool.noConfusion (ha.symm.trans hb)
  exact h false true ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ disjoint trivial

theorem i07NotCoreValid : ∃ S : CoreModel.{0}, S.val.I06cStatement ∧ ¬ S.val.I07Statement := by
  refine ⟨coreWitness,fun _ _ _ _ h => h,?_⟩
  intro h
  exact h false ⟨trivial,trivial⟩

/- Isolate the exact missing correspondence in I.3 under the
   chosen syntax. A4's effect-knowledge inclusion and A5's
   conceptual traversal are deliberately different predicates. -/
def splitKnowledge : EthicaPartI := { blank with
  sharesFeature _ _ := False
  causes c _ := c = false
  dependsForKnowledge _ c := c = false
  includesInKnowledge _ c := c = false
}

theorem splitKnowledgeCore : CoreLaws splitKnowledge := by
  refine ⟨allCoreInBlank.d1,allCoreInBlank.d2Cross,allCoreInBlank.d3,
    allCoreInBlank.d5,allCoreInBlank.a1,allCoreInBlank.a2,?_,?_,?_,
    allCoreInBlank.a6,allCoreInBlank.a7⟩
  · exact ⟨fun _ _ _ h => h.2,fun _ _ _ f => f⟩
  · intro _ _ h; exact ⟨h,h⟩
  · intro _ _ _; exact ⟨fun h => h,fun h => h⟩

theorem i03NotCoreValidUnderSplitReading :
    ∃ S : CoreModel.{0}, ¬ S.val.I03Statement := by
  refine ⟨⟨splitKnowledge,splitKnowledgeCore⟩,?_⟩
  intro h
  exact h false true Bool.noConfusion (fun f => f) rfl

#print axioms i03NotCoreValidUnderSplitReading
def sameCardinalityDifferentReality : EthicaPartI := { blank with
  moreReality x y := x = true ∧ y = false
}

theorem equalSizeInjectionFromMoreReal :
    sameCardinalityDifferentReality.AttrInjection true false := by
  refine ⟨fun _ => ⟨false,rfl⟩,?_⟩
  intro a b _
  apply Subtype.ext
  exact a.property.trans b.property.symm

theorem i09NotCoreValid : ∃ S : CoreModel.{0}, ¬ S.val.I09Statement := by
  have hc := allCoreInBlank
  have hmodel : CoreLaws sameCardinalityDifferentReality :=
    ⟨hc.d1,hc.d2Cross,hc.d3,hc.d5,hc.a1,hc.a2,hc.a3,hc.a4,hc.a5,hc.a6,hc.a7⟩
  refine ⟨⟨sameCardinalityDifferentReality,hmodel⟩,?_⟩
  intro h
  exact (h true false ⟨rfl,rfl⟩).2 equalSizeInjectionFromMoreReal

/- Infinite attributes are genuinely witnessed; no forthcoming
   conclusion about infinitely many effects occurs in CoreLaws. -/
def infinitelyAttributedWithoutConsequences : EthicaPartI := { blank with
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
  isAttributeOf _ x := x = false
  attributeNeeds _ _ := False
  expressesInfEternalEssence _ x := x = false
  expressesEssenceWithoutNegation _ := True
  representsAttribute _ _ := False
  ofAttribute _ _ := False
  followsDirectFromAttribute _ _ := False
  followsUnderModification _ _ _ := False
  inIntellectScope _ := True
}

theorem infiniteAttributeModelCore : CoreLaws infinitelyAttributedWithoutConsequences :=
  ⟨allCoreInBlank.d1,allCoreInBlank.d2Cross,allCoreInBlank.d3,allCoreInBlank.d5,
    allCoreInBlank.a1,allCoreInBlank.a2,allCoreInBlank.a3,allCoreInBlank.a4,
    allCoreInBlank.a5,allCoreInBlank.a6,allCoreInBlank.a7⟩

theorem i16NotCoreValid : ∃ S : CoreModel.{0}, ¬ S.val.I16Statement := by
  refine ⟨⟨infinitelyAttributedWithoutConsequences,infiniteAttributeModelCore⟩,?_⟩
  intro h
  have dg : infinitelyAttributedWithoutConsequences.God false := by
    exact ⟨⟨trivial,trivial⟩,⟨id,fun _ _ e => e,fun _ => rfl⟩,
      fun _ _ => rfl,fun _ _ => rfl⟩
  exact (h false dg).1 true trivial

#print axioms i09NotCoreValid
#print axioms i16NotCoreValid
#print axioms allCoreInBlank
#print axioms i02NotCoreValid
#print axioms i07NotCoreValid
end EthicaPartI.Audit
