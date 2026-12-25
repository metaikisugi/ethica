import Ethica.PartIV.HighestGood

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} {A : EthicaPartIII.Vocabulary N}

/-- A respect is carried by an existing operation, not a new kind of substance. -/
structure Agreement (V : Vocabulary A) (C : ConatusVocabulary A) where
  aidsPower : M.Thing → M.Thing → M.Operation → Prop
  restrainsPower : M.Thing → M.Thing → M.Operation → Prop
  atRespect : M.Thing → M.Thing → M.Operation → Prop
  shares : M.Thing → M.Thing → M.Operation → Prop
  agrees : M.Thing → M.Thing → M.Operation → Prop
  goodAt : M.Thing → M.Thing → M.Operation → Prop
  badAt : M.Thing → M.Thing → M.Operation → Prop
  servesConservation : M.Thing → M.Thing → M.Operation → Prop
  oppositeAt : M.Thing → M.Thing → M.Operation → Prop
  agreementDegree : M.Thing → M.Thing → Nat
  usefulnessDegree : M.Thing → M.Thing → Nat
  b29PowerChangeUsesSameFormalAttribute :
    ∀ g h x a o, M.God g → M.ofAttribute x a →
      (aidsPower h x o ∨ restrainsPower h x o) → N.formalCauseAsAttribute g a (.existence h)
  b29OneAttributeGivesARelevantCommonRespect :
    ∀ h x a o, M.ofAttribute h a → M.ofAttribute x a → atRespect h x o → shares h x o
  b29EvaluationRequiresAnActualPowerChange :
    ∀ h x, V.Good h x ∨ V.Bad h x → ∃ o, atRespect h x o ∧ (aidsPower h x o ∨ restrainsPower h x o)
  b30HarmAtSharedRespectWouldSuppressItInternally :
    ∀ h x o, shares h x o → badAt h x o → C.remainsWithin x h ∧ C.destroys x h
  b30HarmAtRespectMakesTheTwoPowersContrary :
    ∀ h x o, badAt h x o → ∃ y, C.destroys x y ∧ (C.Contraries x y → oppositeAt h x o)
  b31AgreementSharesTheSameRespect :
    ∀ h x o, agrees h x o → shares h x o
  b31OwnConatusHasRelevantPositiveWork :
    ∀ x o, C.tendsToPersist x → servesConservation x x o
  b31AgreementTransportsConservationAtSameRespect :
    ∀ h x o, agrees h x o → servesConservation x x o → servesConservation h x o
  b31NotGoodAndNotBadExcludesConservation :
    ∀ h x o, ¬ goodAt h x o → ¬ badAt h x o → ¬ servesConservation h x o
  b31cEvaluationHasRelevantWitness :
    ∀ h x, V.Good h x → ∃ o, goodAt h x o
  b31cDisagreementIsDifferenceOrOpposition :
    ∀ h x o, ¬ agrees h x o → (∀ r, ¬ shares h x r) ∨ oppositeAt h x o
  b31cOppositeNotGoodAtSameRespect :
    ∀ h x o, oppositeAt h x o → ¬ goodAt h x o
  b31cRankComparisonPreservesNoMoreThanAgreement :
    ∀ h x y, (∃ o, agrees h x o) → (∃ o, agrees h y o) →
      agreementDegree h x ≤ agreementDegree h y → usefulnessDegree h x ≤ usefulnessDegree h y
  b31cStrictAgreementChangesUsefulness :
    ∀ h x y, (∃ o, agrees h x o) → (∃ o, agrees h y o) →
      agreementDegree h x < agreementDegree h y → usefulnessDegree h x < usefulnessDegree h y

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : Vocabulary A} {C : ConatusVocabulary A}
variable (L : Agreement V C) (B : C.ConatusBridges)

theorem IV29 (g h x : S.val.val.Thing) (a b : S.val.val.Attribute)
    (hg : S.val.val.God g) (ah : S.val.val.Exists h) (mh : S.val.val.Mode h)
    (ga : S.val.val.AttributeOf a g) (ha : S.val.val.ofAttribute h a)
    (xb : S.val.val.ofAttribute x b) :
    (∀ o, L.atRespect h x o → (L.aidsPower h x o ∨ L.restrainsPower h x o) → L.shares h x o) ∧
    (V.Good h x ∨ V.Bad h x → ∃ o, L.shares h x o) := by
  have exclusive := (EthicaPartII.Extended.II06 S T g h a hg ah mh ga ha).2
  have route (o : S.val.val.Operation) (scope : L.atRespect h x o)
      (effect : L.aidsPower h x o ∨ L.restrainsPower h x o) : L.shares h x o := by
    have formal := L.b29PowerChangeUsesSameFormalAttribute g h x b o hg xb effect
    have same : b = a := Classical.byContradiction (fun ne => exclusive b ne formal)
    exact L.b29OneAttributeGivesARelevantCommonRespect h x a o ha (same ▸ xb) scope
  exact ⟨route, fun ev =>
    let ⟨o,scope,effect⟩ := L.b29EvaluationRequiresAnActualPowerChange h x ev
    ⟨o,route o scope effect⟩⟩

/-- I.28 gives a finite causal predecessor; it does not identify an arbitrary
    candidate with that predecessor. -/
theorem IV29FiniteOrigin (w : S.val.val.Case) (hw : S.val.val.isCase w)
    (n : S.val.val.FiniteOperativeState w) :
    ∃ p, S.val.val.FiniteOperativePredecessor w p n :=
  EthicaPartI.Extended.I28FinitePredecessor S w hw n

include B in
theorem IV30 (h x : S.val.val.Thing) (o : S.val.val.Operation) (ah : S.val.val.Exists h) :
    (L.shares h x o → ¬ L.badAt h x o) ∧
    (L.badAt h x o → L.oppositeAt h x o) := by
  exact ⟨fun shared bad =>
    let ⟨inside,kills⟩ := L.b30HarmAtSharedRespectWouldSuppressItInternally h x o shared bad
    EthicaPartIII.Extended.III04 S T C B h x ah kills inside,
    fun bad =>
      let ⟨y,kills,transfer⟩ := L.b30HarmAtRespectMakesTheTwoPowersContrary h x o bad
      transfer (EthicaPartIII.Extended.III05 S T C B x y kills)⟩

include B in
theorem IV31 (h x : S.val.val.Thing) (o : S.val.val.Operation)
    (ah : S.val.val.Exists h) (ax : S.val.val.Exists x) (nx : ∀ g, S.val.val.God g → x ≠ g)
    (same : L.agrees h x o) : L.goodAt h x o := by
  have shared := L.b31AgreementSharesTheSameRespect h x o same
  have notBad := (IV30 S T L B h x o ah).1 shared
  have effort := EthicaPartIII.Extended.III06 S T C B x ax nx
  have preserved := L.b31AgreementTransportsConservationAtSameRespect h x o same
    (L.b31OwnConatusHasRelevantPositiveWork x o effort)
  exact Classical.byContradiction (fun notGood =>
    L.b31NotGoodAndNotBadExcludesConservation h x o notGood notBad preserved)

theorem IV31c (g h x : S.val.val.Thing) (a b : S.val.val.Attribute)
    (hg : S.val.val.God g) (ah : S.val.val.Exists h) (mh : S.val.val.Mode h)
    (ga : S.val.val.AttributeOf a g) (ha : S.val.val.ofAttribute h a)
    (xb : S.val.val.ofAttribute x b) (good : V.Good h x) :
    ∃ o, L.goodAt h x o ∧ L.agrees h x o := by
  obtain ⟨o,atGood⟩ := L.b31cEvaluationHasRelevantWitness h x good
  refine ⟨o,atGood,Classical.byContradiction (fun doesNot => ?_)⟩
  cases L.b31cDisagreementIsDifferenceOrOpposition h x o doesNot with
  | inl distinct =>
    obtain ⟨r,shared⟩ := (IV29 S T L g h x a b hg ah mh ga ha xb).2 (.inl good)
    exact distinct r shared
  | inr opposed => exact L.b31cOppositeNotGoodAtSameRespect h x o opposed atGood

theorem IV31cRanks (h x y : S.val.val.Thing)
    (ax : ∃ o, L.agrees h x o) (ay : ∃ o, L.agrees h y o) :
    L.agreementDegree h x ≤ L.agreementDegree h y ↔ L.usefulnessDegree h x ≤ L.usefulnessDegree h y := by
  refine ⟨L.b31cRankComparisonPreservesNoMoreThanAgreement h x y ax ay,fun le => ?_⟩
  exact Classical.byContradiction (fun notLe =>
    Nat.not_lt_of_ge le (L.b31cStrictAgreementChangesUsefulness h y x ay ax (Nat.lt_of_not_ge notLe)))

include B in
theorem IV32 (h x e : S.val.val.Thing) (o : S.val.val.Operation)
    (ah : S.val.val.Exists h) (ng : ∀ g, S.val.val.God g → h ≠ g)
    (pass : A.Suffers h e)
    (ground : L.agrees h x o → C.effectOfPersistence h e)
    (adequacy : C.effectOfActualEssence h e → A.Acts h e) : ¬ L.agrees h x o := by
  intro said
  have ess := ((EthicaPartIII.Extended.III07 S T C B h ah ng).1 e).mpr (ground said)
  exact A.actionAndPassionCannotBeSameEffectInSameScope h e (adequacy ess) pass

end Extended

/-- Not having a feature gives no witness to having a positive feature together. -/
theorem sharedAbsenceWithoutPositiveAgreement :
    ∃ has : Bool → Bool → Prop, (¬ has false true ∧ ¬ has true true) ∧
      ¬ ∃ f, has false f ∧ has true f :=
  ⟨fun x f => x = false ∧ f = false,
    ⟨fun z => Bool.noConfusion z.2,fun z => Bool.noConfusion z.1⟩,
    fun ⟨_,_,h⟩ => Bool.noConfusion h.1⟩

/-- In the absence of the disputed neutral-exclusion premise, neutral support
    is formally possible. This is a local counterexample, not an all-part model. -/
theorem notEvaluatedMayStillConserve :
    ∃ good bad preserved : Bool → Prop, ¬ good true ∧ ¬ bad true ∧ preserved true :=
  ⟨fun _ => False,fun _ => False,fun _ => True,id,id,trivial⟩

/-- The shape of the extant axiom, with no largest power, can coexist with
    an unevaluated preservation contributor. This checks the local entailment
    without representing the full earlier system. -/
theorem dominanceAlonePermitsNeutralPreservation :
    ∃ rank : Nat → Nat, ∃ destroys : Nat → Nat → Prop, ∃ good bad preserves : Nat → Prop,
      (∀ x, ∃ y, rank x < rank y ∧ destroys y x) ∧
      ¬ good 0 ∧ ¬ bad 0 ∧ preserves 0 := by
  refine ⟨id,fun y x => y = x+1,fun _ => False,fun _ => False,fun _ => True,?_,id,id,trivial⟩
  intro x
  exact ⟨x+1,Nat.lt_succ_self x,rfl⟩

end EthicaPartIV

#print axioms EthicaPartIV.Extended.IV29
#print axioms EthicaPartIV.Extended.IV29FiniteOrigin
#print axioms EthicaPartIV.Extended.IV30
#print axioms EthicaPartIV.Extended.IV31
#print axioms EthicaPartIV.Extended.IV31c
#print axioms EthicaPartIV.Extended.IV31cRanks
#print axioms EthicaPartIV.Extended.IV32
