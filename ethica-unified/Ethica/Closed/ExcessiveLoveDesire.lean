import Ethica.Closed.LocalPleasure

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency) (S : F.asAgency.ConstitutionalContext)
  (A : BodilyAptitudeVocabulary F)
  (P : QualitativeExternalPower F.asAgency F.V.evaluation)
  (L : DependenceAtEffect F.asAgency)
  (H : (F.asAgency.atConstitution S).AffectionLayer)
  (B : PassionStrengthLaws F.asAgency S H F.V.evaluation P L)
  (C : CounterPassionLaws F.asAgency S H F.V.evaluation P L B)
  (D : LocalPleasureLaws F S A P L H B C)

structure ExcessiveLoveDesireLaws where
  joyWithIdeaOfExternalCause : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Idea → Prop
  desiresFrom : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  otherDesire : F.M.Case → F.M.Thing → F.M.Thing → Prop
  hindersOtherDesires : F.M.Case → F.M.Thing → F.M.Thing → Prop
  affectDegree : F.M.Case → F.M.Thing → F.M.Thing → Nat
  motivationalImpact : Nat → Nat
  resultingEffort : Nat → Nat
  desireDegree : F.M.Case → F.M.Thing → F.M.Thing → Nat
  pleasureHasJoyWithThisExternalAttribution :
    ∀ w h e c i, D.localizedPleasure w h e → B.contributesToEpisode w h e c →
      F.M.ideatum i = .existence c → F.N.perceivesOccurrenceIdea h i →
      joyWithIdeaOfExternalCause w h e c i
  sameSourceDesireTakesTheResultingEffort :
    ∀ w h desire affect, desiresFrom w h desire affect →
      desireDegree w h desire = resultingEffort (motivationalImpact (affectDegree w h affect))
  strictAffectImpact : ∀ a b, a < b → motivationalImpact a < motivationalImpact b
  strictImpactEffort : ∀ a b, a < b → resultingEffort a < resultingEffort b
  harmfulDominanceIdentifiesCompetingDesires :
    ∀ w h e v, B.stubbornlyAdheres w h e → F.V.evaluation.Bad h e →
      desiresFrom w h v e →
      ∃ d a, otherDesire w h d ∧ desiresFrom w h d a ∧ affectDegree w h a < affectDegree w h e
  strongerDesireFromThisExcessHindersAlternatives :
    ∀ w h e v d, F.V.evaluation.Bad h e → desiresFrom w h v e → otherDesire w h d →
      desireDegree w h d < desireDegree w h v → hindersOtherDesires w h v

/-- Love in the sense of the sixth definition of the affects: the
specified joy together with an idea of the same external cause. -/
def ExcessiveLove (J : ExcessiveLoveDesireLaws F S A P L H B C D)
    (w : F.M.Case) (h e c : F.M.Thing) : Prop :=
  F.V.evaluation.Bad h e ∧ ∃ i, J.joyWithIdeaOfExternalCause w h e c i

/-- Rank comparison from two located affect origins under the
same monotone interpretation. Causal interference is not an
output of the comparison theorem. -/
theorem IV44RankOfNamedDesires (J : ExcessiveLoveDesireLaws F S A P L H B C D)
    (w : F.M.Case) (h v d e a : F.M.Thing)
    (originV : J.desiresFrom w h v e) (originD : J.desiresFrom w h d a)
    (more : J.affectDegree w h a < J.affectDegree w h e) :
    J.desireDegree w h d < J.desireDegree w h v := by
  rw [J.sameSourceDesireTakesTheResultingEffort w h d a originD,
      J.sameSourceDesireTakesTheResultingEffort w h v e originV]
  exact ThroughIIIEmbodied.III37 J.motivationalImpact J.resultingEffort
    J.strictAffectImpact J.strictImpactEffort more

theorem IV44 (J : ExcessiveLoveDesireLaws F S A P L H B C D)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (Y : KnowledgeRoutes F.N) (N₀ : KnowledgeKindBridges F.N Y R E)
    (T : ThroughIIConstitution.ReflectedCertaintyLaws (F.asAgency.atConstitution S) R)
    (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
    (V : CertainUtilityLaws F S R Y T U)
    (BM : BodyMotion F.N) (HB : HumanBodyVocabulary BM) (BP : SixBodyPostulates HB)
    (K : PerceptionBridges HB) (AT : BodilyAptitudeLaws F A U HB)
    (w : F.M.Case) (h e g b c lo hi v : F.M.Thing) (o : F.M.Operation) (i : F.M.Idea)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (ownUnique : ∀ d, F.N.directMindObject h d → d = b)
    (pleasure : D.localizedPleasure w h e) (entry : B.inCase w h e)
    (passive : F.V.core.affect.Suffers h e) (contrib : B.contributesToEpisode w h e c)
    (outside : c ≠ b) (body : B.bodilyEpisode w h e b c o) (strong : P.stronger h c)
    (tag : F.M.ideatum i = .existence c) (seen : F.N.perceivesOccurrenceIdea h i)
    (motivated : J.desiresFrom w h v e) :
    ExcessiveLove F S A P L H B C D J w h e c ∧ J.hindersOtherDesires w h v := by
  obtain ⟨holds,bad⟩ := F.IV43Excess S A U P L H B C D R E X Y N₀ T V BM HB BP K AT
    w h e g b c lo hi o hh fh hg own ownUnique pleasure entry passive contrib outside body strong
  have love := J.pleasureHasJoyWithThisExternalAttribution w h e c i pleasure contrib tag seen
  obtain ⟨d,a,other,origin,more⟩ := J.harmfulDominanceIdentifiesCompetingDesires w h e v holds bad motivated
  have compared := F.IV44RankOfNamedDesires S A P L H B C D J w h v d e a motivated origin more
  exact ⟨⟨bad,i,love⟩,J.strongerDesireFromThisExcessHindersAlternatives w h e v d bad motivated other compared⟩

end EthicaClosed.ThroughIVAgency
