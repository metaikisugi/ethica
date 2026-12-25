import Ethica.PartIV.TruthAndPassion

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : Vocabulary A}

structure FinitudeBridges (C : ConatusVocabulary A) (P : PartialityBridges A) where
  finiteDivineExpression : M.Thing → Prop
  b04SameProfileMakesFiniteExpression :
    ∀ h, N.human h → M.Exists h → C.SameOperativeProfile h → finiteDivineExpression h
  b04StrongerExternalMeansVulnerability :
    ∀ h c, N.human h → finiteDivineExpression h → V.eligibleSingular c →
      V.powerRank h < V.powerRank c → ∃ x, A.Suffers h x ∧ ¬ V.explicableThroughOwnLaws h x

structure PassionDynamics (P : PartialityBridges A) where
  externalContribution : M.Thing → M.Thing → M.Thing → Prop
  intensity : M.Thing → M.Thing → M.Time → Nat
  growth : M.Thing → M.Thing → M.Time → Int
  sustainedForce : M.Thing → M.Thing → M.Time → Nat
  fromRelativeIntensity : Nat → Nat → Nat
  fromRelativeGrowth : Nat → Nat → Int
  fromRelativeForce : Nat → Nat → Nat
  b05ExplanationNeedsExternalWitness :
    ∀ h x, P.dependsOnOtherForThisEffect h x → ∃ c, externalContribution h x c
  b05SameEpisodeUsesRelativeForce :
    ∀ h x c t, externalContribution h x c →
      intensity h x t = fromRelativeIntensity (V.powerRank c) (V.powerRank h) ∧
      growth h x t = fromRelativeGrowth (V.powerRank c) (V.powerRank h) ∧
      sustainedForce h x t = fromRelativeForce (V.powerRank c) (V.powerRank h)
  b06GreaterCauseCanBeRealized :
    ∀ h c, V.eligibleSingular c → V.powerRank h < V.powerRank c →
      ∃ x t, A.Suffers h x ∧ externalContribution h x c ∧ 0 < sustainedForce h x t ∧
        V.powerRank h < fromRelativeForce (V.powerRank c) (V.powerRank h)

structure CounterAffectBridges (V : Vocabulary A) (P : PartialityBridges A)
    (U : PassionDynamics (V := V) P) where
  reducedOrRemoved : M.Thing → M.Thing → M.Time → Prop
  bodilyCounterepisode : M.Thing → M.Thing → M.Thing → M.Time → Prop
  bodyOpposition : M.Thing → M.Thing → Prop
  bodilyForce : M.Thing → Nat
  b07ChangeRequiresStrongerOpposingBodilyState :
    ∀ h x c t, U.externalContribution h x c → reducedOrRemoved h x t →
      ∃ y, bodilyCounterepisode h x y t ∧ bodyOpposition y x ∧ bodilyForce x < bodilyForce y
  b07ThatStateYieldsSameCounteraffect :
    ∀ h x y t, bodilyCounterepisode h x y t → bodyOpposition y x →
      bodilyForce x < bodilyForce y →
      ∃ z i, A.ideaOfModification i y ∧ N.perceivesOccurrenceIdea h i ∧
        V.OpposedAffects h x z ∧ U.intensity h x t < U.intensity h z t

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} (V : Vocabulary A)
variable (C : ConatusVocabulary A) (B : C.ConatusBridges) (P : PartialityBridges A)
variable (U : PassionDynamics (V := V) P)

include B in
theorem IV04 (ax : V.DominanceAxiom C) (F : FinitudeBridges (V := V) C P)
    (h : S.val.val.Thing) (human : T.val.val.human h) (actual : S.val.val.Exists h)
    (nongod : ∀ g, S.val.val.God g → h ≠ g) (singular : V.eligibleSingular h) :
    P.partOfNature h ∧ ∃ x, A.Suffers h x ∧ ¬ V.explicableThroughOwnLaws h x := by
  have finite := F.b04SameProfileMakesFiniteExpression h human actual (EthicaPartIII.Extended.III07 S T C B h actual nongod).1
  obtain ⟨c,member,larger⟩ := V.IV03 C ax h singular 0
  obtain ⟨x,pass,notOnly⟩ := F.b04StrongerExternalMeansVulnerability h c human finite member (by simpa using larger)
  exact ⟨(IV02 S T A P h x human pass).1,x,pass,notOnly⟩

theorem IV05 (h x : S.val.val.Thing) (t : S.val.val.Time)
    (human : T.val.val.human h) (pass : A.Suffers h x) :
    ∃ c, U.externalContribution h x c ∧
      U.intensity h x t = U.fromRelativeIntensity (V.powerRank c) (V.powerRank h) ∧
      U.growth h x t = U.fromRelativeGrowth (V.powerRank c) (V.powerRank h) ∧
      U.sustainedForce h x t = U.fromRelativeForce (V.powerRank c) (V.powerRank h) := by
  obtain ⟨c,source⟩ := U.b05ExplanationNeedsExternalWitness h x (IV02 S T A P h x human pass).2
  exact ⟨c,source,U.b05SameEpisodeUsesRelativeForce h x c t source⟩

theorem IV06 (ax : V.DominanceAxiom C) (h : S.val.val.Thing) (singular : V.eligibleSingular h) :
    ∃ x t, A.Suffers h x ∧ V.powerRank h < U.sustainedForce h x t := by
  obtain ⟨c,member,more⟩ := V.IV03 C ax h singular 0
  obtain ⟨x,t,pass,contributes,_,stronger⟩ := U.b06GreaterCauseCanBeRealized h c member (by simpa using more)
  exact ⟨x,t,pass,(U.b05SameEpisodeUsesRelativeForce h x c t contributes).2.2.symm ▸ stronger⟩

theorem IV07 (K : CounterAffectBridges V P U) (h x : S.val.val.Thing) (t : S.val.val.Time)
    (human : T.val.val.human h) (pass : A.Suffers h x) (changed : K.reducedOrRemoved h x t) :
    ∃ z y i, A.ideaOfModification i y ∧ T.val.val.perceivesOccurrenceIdea h i ∧
      V.OpposedAffects h x z ∧ U.intensity h x t < U.intensity h z t ∧
      K.bodyOpposition y x ∧ K.bodilyForce x < K.bodilyForce y := by
  obtain ⟨c,source,_⟩ := IV05 S T V P U h x t human pass
  obtain ⟨y,bodily,opposed,stronger⟩ := K.b07ChangeRequiresStrongerOpposingBodilyState h x c t source changed
  obtain ⟨z,i,idea,perception,opposition,intensity⟩ := K.b07ThatStateYieldsSameCounteraffect h x y t bodily opposed stronger
  exact ⟨z,y,i,idea,perception,opposition,intensity,opposed,stronger⟩

theorem IV07c (K : CounterAffectBridges V P U) (h x : S.val.val.Thing) (t : S.val.val.Time)
    (human : T.val.val.human h) (pass : A.Suffers h x) (changed : K.reducedOrRemoved h x t) :
    ∃ y i, A.ideaOfModification i y ∧ T.val.val.perceivesOccurrenceIdea h i ∧
      K.bodyOpposition y x ∧ K.bodilyForce x < K.bodilyForce y := by
  obtain ⟨_,y,i,idea,perc,_,_,opp,power⟩ := IV07 S T V P U K h x t human pass changed
  exact ⟨y,i,idea,perc,opp,power⟩
end Extended

structure EvaluativeAwareness (V : Vocabulary A) where
  awarePositiveOf : M.Thing → M.Thing → Prop
  awareNegativeOf : M.Thing → M.Thing → Prop
  positivePreservesAndIsKnown : ∀ h e, awarePositiveOf h e ↔ V.usefulTo h e ∧ V.certainlyKnowsUseful h e
  negativeObstructsAndIsKnown : ∀ h e, awareNegativeOf h e ↔
    ∃ g, V.Good h g ∧ V.blocksHaving h e g ∧ V.certainlyKnowsObstruction h e g

theorem IV08 (W : EvaluativeAwareness V) (h e : M.Thing) :
    (V.Good h e ↔ W.awarePositiveOf h e) ∧ (V.Bad h e ↔ W.awareNegativeOf h e) :=
  ⟨(W.positivePreservesAndIsKnown h e).symm,(W.negativeObstructsAndIsKnown h e).symm⟩

/-- An affect whose excitation stops can decay without an opposing signal
    in a model that does not impose the specific IV.7 causal assumption. -/
theorem removalDoesNotFollowOnlyFromAnOpponent :
    ∃ strength : Bool → Nat, ∃ opposing : Bool → Prop,
      0 < strength false ∧ strength true = 0 ∧ ¬ opposing true :=
  ⟨fun t => if t then 0 else 1,fun _ => False,by decide,rfl,id⟩

theorem pleasantAppearanceNeedNotBeCertainUtility :
    ∃ pleasure useful known : Bool → Prop, pleasure true ∧ ¬ (useful true ∧ known true) :=
  ⟨fun _ => True,fun _ => True,fun _ => False,trivial,fun pair => pair.2⟩

end EthicaPartIV
#print axioms EthicaPartIV.Extended.IV04
#print axioms EthicaPartIV.Extended.IV05
#print axioms EthicaPartIV.Extended.IV06
#print axioms EthicaPartIV.Extended.IV07
#print axioms EthicaPartIV.IV08
