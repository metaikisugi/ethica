import Ethica.Closed.ChoiceAcrossTime

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M) (G : ScopedAgencyLaws F.affect)
  (P : QualitativeParallelPower F) (I : QualitativeImageEffort F A P)
  (V : ImaginedFates F A E D P I) (Q : PracticalIntent F A P I)

structure FreeLifeFocus (J : FearGuidance F) (K : JudgmentTendencyLaws F A E D P I Q)
    (L : DirectPursuitConsequences F A E D W M P I Q K) where
  livesByReasonAloneHere : F.M.Thing → F.M.Time → Prop
  topicIsDeath : F.M.Thing → F.M.Thing → Prop
  goodsOfLiving : F.M.Thing → F.M.Thing → Prop
  meditatesOnLife : F.M.Thing → F.M.Time → Prop
  deathNoHigherThanOtherConcerns : F.M.Thing → F.M.Time → Prop
  underReasonOnlyThisGuidanceWouldBeRational :
    ∀ h f a t, livesByReasonAloneHere h t → J.movedToThisGoodBy h f a t → M.reasonDirects h f
  directLifePreservationDeterminesPracticalFocus :
    ∀ h d f a e t, goodsOfLiving h e → L.directlyPursues h d e t →
      M.preservesThroughOwnPower h d → ¬ J.movedToThisGoodBy h f a t →
      meditatesOnLife h t ∧ deathNoHigherThanOtherConcerns h t

include B in
/-- Living by reason alone excludes this fearful motive, not
every thought or representation about the feared event. -/
theorem IV67NoFearAsThisMotive (S : SadnessInScope F A E D) (J : FearGuidance F)
    (T : TemporalImageCore F A) (U : DatedDoubt F A T)
    (K : JudgmentTendencyLaws F A E D P I Q) (L : DirectPursuitConsequences F A E D W M P I Q K)
    (R : FreeLifeFocus F A E D W M P I Q J K L)
    (h f a danger : F.M.Thing) (j : F.M.Idea) (t : F.M.Time) (r : TimeReference)
    (onlyReason : R.livesByReasonAloneHere h t)
    (fear : F.IsHopeOrFear A E D T U h f j t r .sadness)
    (triesAvoiding : J.doesThisGoodToAvoid h a danger t) :
    ¬ J.movedToThisGoodBy h f a t := by
  intro guided
  have no := (F.IV63 A E D W M B S J T U h f a danger j t r fear guided triesAvoiding).2.2
  exact no (R.underReasonOnlyThisGuidanceWouldBeRational h f a t onlyReason guided)

include B V in
theorem IV67 (S : SadnessInScope F A E D) (J : FearGuidance F)
    (T : TemporalImageCore F A) (U : DatedDoubt F A T)
    (K : JudgmentTendencyLaws F A E D P I Q) (L : DirectPursuitConsequences F A E D W M P I Q K)
    (Jd : SameEndDesire F) (Nd : OwnPowerDesireLaws F A E W M G Jd)
    (R : FreeLifeFocus F A E D W M P I Q J K L)
    (h g b f a danger d e : F.M.Thing) (i j : F.M.Idea) (o : F.M.Operation)
    (t : F.M.Time) (r : TimeReference)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (onlyReason : R.livesByReasonAloneHere h t) (aboutDeath : R.topicIsDeath h danger)
    (fear : F.IsHopeOrFear A E D T U h f j t r .sadness)
    (deathContent : F.M.ideatum j = .existence danger)
    (triesAvoiding : J.doesThisGoodToAvoid h a danger t)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (seen : F.N.perceivesOccurrenceIdea h i) (cause : G.causedThroughIdea h i d)
    (ad : F.N.AdequateIdea i) (desire : E.Desire h d t)
    (good : L.goodKnownThroughReason h d e t) (side : L.pursuingGoodPreventsThisHarm h e danger t)
    (lifeEnd : R.goodsOfLiving h e) :
    R.topicIsDeath h danger ∧ F.M.ideatum j = .existence danger ∧
      ¬ J.movedToThisGoodBy h f a t ∧ L.directlyPursues h d e t ∧ L.indirectlyAvoids h d danger t ∧
      R.meditatesOnLife h t ∧ R.deathNoHigherThanOtherConcerns h t := by
  have without := F.IV67NoFearAsThisMotive A E D W M B P I Q S J T U K L R
    h f a danger j t r onlyReason fear triesAvoiding
  obtain ⟨direct,indirect,_⟩ := F.IV63c A E D W M B P I V Q G K L Jd Nd h g b d e danger i o t
    human finite hg own body affects unblocked seen cause ad desire good side
  have preserve := (((F.asPracticalAgency G W M B).IV24FromIdea h d i human finite seen cause).mp ad).2.2.1
  exact ⟨aboutDeath,deathContent,without,direct,indirect,
    R.directLifePreservationDeterminesPracticalFocus h d f a e t lifeEnd direct preserve without⟩

include B in
/-- The exclusion of fear as this rational motive uses III.59's
conclusion only; its positive classification as a passion and
an independent proof of the avoidance aim are not needed here. -/
theorem IV67NoFearAsThisMotiveFromIII59
    (conclusion : ∀ h x t k, F.ImitatedFeeling A E D h x t k →
      F.affect.Acts h x → k = .joy ∨ k = .desire)
    (J : FearGuidance F) (T : TemporalImageCore F A) (U : DatedDoubt F A T)
    (K : JudgmentTendencyLaws F A E D P I Q) (L : DirectPursuitConsequences F A E D W M P I Q K)
    (R : FreeLifeFocus F A E D W M P I Q J K L)
    (h f a : F.M.Thing) (j : F.M.Idea) (t : F.M.Time) (r : TimeReference)
    (onlyReason : R.livesByReasonAloneHere h t)
    (fear : F.IsHopeOrFear A E D T U h f j t r .sadness) :
    ¬ J.movedToThisGoodBy h f a t := by
  intro guided
  have no := (F.noVirtueOrReasonFromIII59Conclusion A E D W M B conclusion h f t fear.2.1).2
  exact no (R.underReasonOnlyThisGuidanceWouldBeRational h f a t onlyReason guided)

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed.ThroughIIIAgency
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIAgency) (K : F.ConstitutionalContext)
  (V : EthicaPartIV.Vocabulary F.layer.affect) (B : ConsciousEvaluationLaws F V)

structure FreedomFromBirth where
  bornFreeAndStillFree : F.M.Thing → F.M.Time → Prop
  formsComparativeGoodConcept : F.M.Thing → F.M.Time → Prop
  formsComparativeBadConcept : F.M.Thing → F.M.Time → Prop
  underThisHypothesisAllPerceivedIdeasAreAdequate :
    ∀ h t, bornFreeAndStillFree h t → ∀ i, F.N.perceivesOccurrenceIdea h i → F.N.AdequateIdea i
  badConceptHasThisConsciousOccurrence :
    ∀ h t, formsComparativeBadConcept h t → ∃ b e o, F.N.directMindObject h b ∧
      F.N.objectOccurrence b o ∧ B.concerns h e b o ∧ V.Bad h e
  goodConceptInThisSensePresupposesBad :
    ∀ h t, formsComparativeGoodConcept h t → formsComparativeBadConcept h t

theorem IV68 (R : (F.atConstitution K).ReflectionLayer)
    (T : MetaperceptionBridges (F.atConstitution K).N R.links)
    (L : BadAwarenessLink F V B) (J : FreedomFromBirth F V B)
    (h g : F.M.Thing) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g)
    (suppose : J.bornFreeAndStillFree h t) :
    ¬ J.formsComparativeGoodConcept h t ∧ ¬ J.formsComparativeBadConcept h t := by
  have noBad : ¬ J.formsComparativeBadConcept h t := by
    intro concept
    obtain ⟨b,e,o,own,occurs,subject,bad⟩ := J.badConceptHasThisConsciousOccurrence h t concept
    exact F.IV64c K V B R T L h g b e o human finite god own occurs subject
      (J.underThisHypothesisAllPerceivedIdeasAreAdequate h t suppose) bad
  exact ⟨fun good => noBad (J.goodConceptInThisSensePresupposesBad h t good),noBad⟩

structure AbsoluteBirthFreedom (P : QualitativeExternalPower F V) (A : DependenceAtEffect F)
    (H : FinitePassivityLaws F V P A) (J : FreedomFromBirth F V B) where
  freedomExcludesAnyExtrinsicChange : ∀ h t, J.bornFreeAndStillFree h t → H.soleChangesPossible h

theorem IV68s (P : QualitativeExternalPower F V) (A : DependenceAtEffect F)
    (H : FinitePassivityLaws F V P A) (J : FreedomFromBirth F V B)
    (h g : F.M.Thing) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (singular : V.eligibleSingular h)
    (god : F.M.God g) (produced : F.M.produces g h)
    (absolute : AbsoluteBirthFreedom F V B P A H J) :
    ¬ J.bornFreeAndStillFree h t := by
  intro suppose
  exact (F.IV04 V P A H h g human finite singular god produced).2 (absolute.freedomExcludesAnyExtrinsicChange h t suppose)

end EthicaClosed.ThroughIIIAgency

#print axioms EthicaClosed.ThroughIIIEmbodied.IV67NoFearAsThisMotiveFromIII59
