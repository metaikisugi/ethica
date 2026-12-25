import Ethica.PartIV.Presence

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : Vocabulary A}

structure ReasonCompetition (V : Vocabulary A) (P : PartialityBridges A)
    (U : PassionDynamics (V := V) P) where
  informedDesireStrength : M.Thing → M.Thing → M.Time → Nat
  passionateDesireStrength : M.Thing → M.Thing → M.Time → Nat
  contraryDesires : M.Thing → M.Thing → M.Thing → Prop
  restrainedDesire : M.Thing → M.Thing → M.Time → Prop
  b15InformedDesireLimitedByOwnPower :
    ∀ h good t, V.Good h good → informedDesireStrength h good t ≤ V.powerRank h
  b15PowerfulPassionYieldsEffectiveContraryDesire :
    ∀ h x good t, V.Good h good → A.Suffers h x → V.powerRank h < U.sustainedForce h x t →
      ∃ z, contraryDesires h good z ∧ U.sustainedForce h x t ≤ passionateDesireStrength h z t
  b15DominatingContraryDesireRestrains :
    ∀ h good z t, contraryDesires h good z →
      informedDesireStrength h good t < passionateDesireStrength h z t → restrainedDesire h good t

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} (V : Vocabulary A)
variable (C : ConatusVocabulary A) (B : C.ConatusBridges) (P : PartialityBridges A)
variable (U : PassionDynamics (V := V) P)

include B in
theorem IV14 (R : TruthBridges T.val.val) (E : ErrorVocabulary T.val.val R)
    (X : ErrorBridges T.val.val E) (F : IdeaPersistenceBridges A R E C)
    (K : CounterAffectBridges V P U)
    (h x : S.val.val.Thing) (i : S.val.val.Idea) (t : S.val.val.Time)
    (human : T.val.val.human h) (pass : A.Suffers h x)
    (error : E.judgmentFalseIn i h) :
    ¬ F.suppressedByTruthAlone h i ∧
      (K.reducedOrRemoved h x t → ∃ z y j, A.ideaOfModification j y ∧
        T.val.val.perceivesOccurrenceIdea h j ∧ V.OpposedAffects h x z ∧ U.intensity h x t < U.intensity h z t) := by
  refine ⟨IV01 S T A C B R E X F i h error,?_⟩
  intro changed
  obtain ⟨z,y,j,idea,seen,opp,strong,_,_⟩ := IV07 S T V P U K h x t human pass changed
  exact ⟨z,y,j,idea,seen,opp,strong⟩

theorem IV15 (G : ReasonCompetition V P U) (ax : V.DominanceAxiom C)
    (h good : S.val.val.Thing) (hs : V.eligibleSingular h) (goodness : V.Good h good) :
    ∃ t z, G.contraryDesires h good z ∧
      G.informedDesireStrength h good t < G.passionateDesireStrength h z t ∧ G.restrainedDesire h good t := by
  obtain ⟨x,t,pass,over⟩ := IV06 S T V C P U ax h hs
  obtain ⟨z,opposed,fits⟩ := G.b15PowerfulPassionYieldsEffectiveContraryDesire h x good t goodness pass over
  have smaller := G.b15InformedDesireLimitedByOwnPower h good t goodness
  have strict : G.informedDesireStrength h good t < G.passionateDesireStrength h z t := by omega
  exact ⟨t,z,opposed,strict,G.b15DominatingContraryDesireRestrains h good z t opposed strict⟩
end Extended

/-- The same opposing force may defeat future-directed desire without
    defeating its matched present-directed comparison. -/
theorem IV16 (now future : Int) (weaker : future < now) :
    (∀ opposition, now < opposition → future < opposition) ∧
    ∃ opposition, future < opposition ∧ ¬ now < opposition :=
  ⟨fun _ big => Int.lt_trans weaker big,⟨now,weaker,Int.lt_irrefl now⟩⟩

theorem IV17 (now possible contingent : Int) (weak : contingent < possible)
    (weakerThanNow : possible < now) :
    (∀ opposition, now < opposition → contingent < opposition) ∧
    ∃ opposition, contingent < opposition ∧ ¬ now < opposition :=
  IV16 now contingent (Int.lt_trans weak weakerThanNow)

/-- Fix a desire-response law for the same agent and episode instead of
    identifying presentation scores directly with desire strengths. -/
theorem IV16FromPresence {W : BodyMotion N} {Q : HumanBodyVocabulary W}
    {J : ImaginationVocabulary Q} {E : AffectiveRecall J} {D : AssociatedPower E}
    (S : PresentationStrength D) (h x : M.Thing) (t : M.Time) (now future : Nat)
    (force : Int → Int) (ordered : ∀ a b, a < b → force a < force b)
    (fixed : S.extraSupport h x t now = S.extraSupport h x t future)
    (excluded : S.exclusion h x t now < S.exclusion h x t future) :
    ∃ opposition, force (S.score h x t future) < opposition ∧
      ¬ force (S.score h x t now) < opposition :=
  (IV16 _ _ (ordered _ _ (S.IV09 h x t now future fixed excluded))).2

theorem IV18 (baseline positiveContribution inhibition : Int)
    (joy : 0 < positiveContribution) (sorrow : 0 ≤ inhibition) :
    baseline - inhibition < baseline + positiveContribution := by omega

theorem unequalBaselineCanReverseJoyAndSorrowComparison :
    ∃ joyBase sorrowBase gain inhibition : Int, 0 < gain ∧ 0 ≤ inhibition ∧
      joyBase + gain < sorrowBase - inhibition :=
  ⟨1,10,2,1,by decide,by decide,by decide⟩

end EthicaPartIV
#print axioms EthicaPartIV.Extended.IV14
#print axioms EthicaPartIV.Extended.IV15
#print axioms EthicaPartIV.IV16
#print axioms EthicaPartIV.IV17
#print axioms EthicaPartIV.IV18
