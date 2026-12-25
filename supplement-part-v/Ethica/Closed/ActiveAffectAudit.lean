import Ethica.Closed.SelfContemplation
import Ethica.PartIII.ActiveAffects

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII

/-- Range coverage and recoverability are logically different
requirements, not consequences of merely involving an object. -/
structure SpeciesCorrespondence (Obj Aff : Type) where
  induced : Obj → Aff
  identifiesObjectKind : Aff → Obj
  b56AttributionRetainsObjectKind : ∀ x, identifiesObjectKind (induced x) = x
  b56NoExtraAffectKindInScope : ∀ y, induced (identifiesObjectKind y) = y

theorem III56 {Obj Aff : Type} (B : SpeciesCorrespondence Obj Aff) :
    (∀ x y, B.induced x = B.induced y → x = y) ∧
    (∀ y, ∃ x, B.induced x = y) :=
  ⟨fun x y eq => (B.b56AttributionRetainsObjectKind x).symm.trans
    ((congrArg B.identifiesObjectKind eq).trans (B.b56AttributionRetainsObjectKind y)),
   fun y => ⟨B.identifiesObjectKind y,B.b56NoExtraAffectKindInScope y⟩⟩

theorem affectKindCanForgetObjectKind :
    ∃ f : Bool → Unit, false ≠ true ∧ f false = f true :=
  EthicaPartIII.distinctObjectsCanCollapseUnderAffectClassifier

variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)

/-- Compare an essence descriptor and an affect descriptor in one
fixed explanatory respect. This is not equality of metric distance. -/
structure IndividualContrast (EssenceMark AffectMark : Type) where
  essenceMark : F.M.Thing → EssenceMark
  responseMark : ImitatedKind → F.M.Thing → F.M.Time → AffectMark
  recognizableEssence : ImitatedKind → F.M.Time → AffectMark → EssenceMark
  throughSameCondition : ImitatedKind → F.M.Time → EssenceMark → AffectMark
  b57SameConditionPreservesMark :
    ∀ k h t, responseMark k h t = throughSameCondition k t (essenceMark h)
  b57ResponseRecoversEssenceMark :
    ∀ k h t, recognizableEssence k t (responseMark k h t) = essenceMark h

theorem III57 {EssenceMark AffectMark : Type} (U : IndividualContrast F EssenceMark AffectMark)
    (k : ImitatedKind) (h j : F.M.Thing) (t : F.M.Time) :
    U.essenceMark h ≠ U.essenceMark j ↔ U.responseMark k h t ≠ U.responseMark k j t := by
  constructor
  · intro different equal
    exact different ((U.b57ResponseRecoversEssenceMark k h t).symm.trans
      ((congrArg (U.recognizableEssence k t) equal).trans (U.b57ResponseRecoversEssenceMark k j t)))
  · intro different equal
    apply different
    rw [U.b57SameConditionPreservesMark, U.b57SameConditionPreservesMark, equal]

def agencyOnThisBody (L : ScopedAgencyLaws F.affect) : ThroughIIIAgency :=
  ⟨F.persistence,L,F.C.humanOrigin,F.C.constitution,F.C.partInIntellect⟩

structure ActiveAffecting (L : ScopedAgencyLaws F.affect)
    (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
    (G : ContemplationOfPower F A E D S) where
  contemplationFromReflection : F.M.Thing → F.M.Idea → F.M.Idea → F.M.Operation → F.M.Time → Prop
  b58AdequateReflectionAttendsOwnPower :
    ∀ h i j t, F.N.AdequateIdea i → F.N.AdequateIdea j →
      F.M.ideatum j = .existence (F.N.ideaMode i) → F.N.perceivesOccurrenceIdea h j →
      ∃ o, contemplationFromReflection h i j o t ∧ S.knowsSelf h ∧ G.attendsToOwnPower h o t
  b58JoyBelongsToAdequateEffect :
    ∀ h i j o effect x t, L.causedThroughIdea h i effect → F.affect.Acts h effect →
      contemplationFromReflection h i j o t →
      G.fromContemplation h o x t → F.Felt A E D h x t .joy → F.affect.Acts h x
  b58DesireBelongsToAdequateEffort :
    ∀ h i effect t, F.conatus.tendsToPersist h → L.causedThroughIdea h i effect →
      F.affect.Acts h effect → ∃ z, F.affect.Acts h z ∧ E.Desire h z t

theorem III58 (L : ScopedAgencyLaws F.affect)
    (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
    (G : ContemplationOfPower F A E D S) (U : ActiveAffecting F A E D L S G)
    (T : TruthBridges F.N) (C : ThroughIIConstitution.ReflectedCertaintyLaws F.C T)
    (h g : F.M.Thing) (i : F.M.Idea) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (god : F.M.God g)
    (finiteIdea : F.M.FiniteDeterminate (F.N.ideaMode i))
    (seen : F.N.perceivesOccurrenceIdea h i) (truth : F.M.isTrueIdea i)
    (here : C.hasTruthInThisPerspective h i) :
    (∃ x, F.affect.Acts h x ∧ F.Felt A E D h x t .joy) ∧
    (∃ z, F.affect.Acts h z ∧ E.Desire h z t) := by
  have adequate := (C.trueInUsIsAdequate h i seen truth here).1
  obtain ⟨_,j,rj,_,seenJ,adequateJ,_⟩ := F.C.II43 T C h g i human finite.1 god finiteIdea seen truth here
  obtain ⟨o,link,knows,attends⟩ := U.b58AdequateReflectionAttendsOwnPower h i j t adequate adequateJ rj seenJ
  obtain ⟨x,fromO,joy⟩ := G.b53RecognitionOfPowerIsAffirming h o t knows attends
  obtain ⟨⟨effect,fromI⟩,classifies⟩ := (F.agencyOnThisBody L).III01 h i human finite.1 seen
  have active := (classifies effect fromI).1 adequate
  exact ⟨⟨x,U.b58JoyBelongsToAdequateEffect h i j o effect x t fromI active link fromO joy,joy⟩,
    U.b58DesireBelongsToAdequateEffort h i effect t (F.persistence.III06 h finite) fromI active⟩

structure SadnessInScope : Prop where
  b59ThisSadnessIsPassive : ∀ h x t, F.Felt A E D h x t .sadness → F.affect.Suffers h x

theorem III59 (U : SadnessInScope F A E D) (h x : F.M.Thing) (t : F.M.Time)
    (k : ImitatedKind) (classified : F.ImitatedFeeling A E D h x t k) (active : F.affect.Acts h x) :
    k = .joy ∨ k = .desire := by
  cases k with
  | joy => exact .inl rfl
  | desire => exact .inr rfl
  | sadness => exact False.elim $
      (F.affect.actionAndPassionCannotBeSameEffectInSameScope h x active (U.b59ThisSadnessIsPassive h x t classified))

/-- The conclusion of III.59 is equivalent to exclusion of active
sadness. It does not by itself assign a partial cause to every
sadness. The latter is the stronger premise of the printed route. -/
theorem III59IffExcludesActiveSadness :
    (∀ h x t k, F.ImitatedFeeling A E D h x t k → F.affect.Acts h x →
      k = .joy ∨ k = .desire) ↔
    (∀ h x t, F.Felt A E D h x t .sadness → ¬ F.affect.Acts h x) := by
  constructor
  · intro conclusion h x t sad active
    rcases conclusion h x t .sadness sad active with bad | bad <;> cases bad
  · intro noSadAct h x t k feeling active
    cases k with
    | joy => exact .inl rfl
    | desire => exact .inr rfl
    | sadness => exact (noSadAct h x t feeling active).elim

end EthicaClosed.ThroughIIIEmbodied
#print axioms EthicaClosed.ThroughIIIEmbodied.III56
#print axioms EthicaClosed.ThroughIIIEmbodied.affectKindCanForgetObjectKind
#print axioms EthicaClosed.ThroughIIIEmbodied.III57
#print axioms EthicaClosed.ThroughIIIEmbodied.III58
#print axioms EthicaClosed.ThroughIIIEmbodied.III59

#print axioms EthicaClosed.ThroughIIIEmbodied.III59IffExcludesActiveSadness
