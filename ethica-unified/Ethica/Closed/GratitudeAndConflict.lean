import Ethica.Closed.AffectiveReversals
import Ethica.PartIII.Conflict

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
variable (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
variable (V : ImaginedFates F A E D P R)

inductive GiftMotive | love | anticipatedEsteem

structure ExpectedGratitude where
  gaveBenefit : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → GiftMotive → Prop
  expectedResponse : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  judgedUngrateful : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b42GratitudeExpectedAsFavoredImage :
    ∀ h e gift z t r, gaveBenefit h e gift t r → expectedResponse h e gift z t →
      F.AffectiveOrientation A E D h z t .joy
  b42UngratefulJudgmentExcludesExpectedImage :
    ∀ h e gift z x t, expectedResponse h e gift z t → judgedUngrateful h e gift x t →
      V.destroyedImage .protect h z x t

theorem III42 (S : ExpectedGratitude F A E D P R V)
    (h g b e gift z x : F.M.Thing) (t : F.M.Time) (r : GiftMotive)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b z t)
    (benefit : S.gaveBenefit h e gift t r) (expectation : S.expectedResponse h e gift z t)
    (judgment : S.judgedUngrateful h e gift x t) :
    F.Felt A E D h x t .sadness := by
  have love := S.b42GratitudeExpectedAsFavoredImage h e gift z t r benefit expectation
  have loss := S.b42UngratefulJudgmentExcludesExpectedImage h e gift z x t expectation judgment
  exact (F.III19 A E D P R V h g b z x episode.operation t human finite hg own
    episode.body episode.occurs episode.openImage love).2 loss

section PresentedResponse

variable (J' : EarlierScopedImitation F A E D)

/-- The observer's lack of a self-ascription does not itself
choose a source for the borrowed joy. Source must match the
other person's depicted favorable attitude in the same image. -/
structure EarlierDirectedFavor where
  depictsLoveForObserver : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Time → Prop
  seesOwnCausation : F.M.Thing → F.M.Thing → F.M.Time → Prop
  attributesOnThisDepiction :
    ∀ h b e o i x t, depictsLoveForObserver h i e t → ¬ seesOwnCausation h e t →
      J'.responseOfSameKind b o i x .joy → F.Felt A E D h x t .joy → E.attributesExternally h e x t

theorem III41FromEarlierFavor (L : EarlierDirectedFavor F A E D J')
    (h g b e y : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : J'.similarInThisOperation b e o) (neutral : F.NoEarlierLoveOrHate A E D h e t)
    (depicted : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      J'.depictsAffect h i e y t .joy ∧ L.depictsLoveForObserver h i e t)
    (notOwn : ¬ L.seesOwnCausation h e t) :
    F.AffectiveOrientation A E D h e t .joy := by
  obtain ⟨i,x,rep,here,same,felt⟩ := F.III27AtEarlierNeutrality A E D J' h g b e y o t .joy human actual
    hg own body affects unblocked similar neutral (fun i r p => (depicted i r p).1)
  exact ⟨x,felt,L.attributesOnThisDepiction h b e o i x t (depicted i rep here).2 notOwn same felt⟩

variable (P' : QualitativeParallelPower F) (R' : PresentedImageEffort F A P')
    (V' : PresentedFateLaws F A E D P' R')

/-- The recipient e, gift, expected returned response z, and actual
felt sadness x have distinct roles. No state of the recipient's mind
is asserted by a disappointed expectation. -/
structure PresentedExpectedResponse where
  gaveBenefit : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → GiftMotive → Prop
  expectsThanks : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  takesThisThanksAsMissing : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  expectedThanksIsLovedImage : ∀ h e gift z t r, gaveBenefit h e gift t r → expectsThanks h e gift z t →
    F.AffectiveOrientation A E D h z t .joy
  disappointmentExcludesSameImage : ∀ h e gift z x t, expectsThanks h e gift z t →
    takesThisThanksAsMissing h e gift z x t → V'.destroyedImage .protect h z x t

theorem III42Presented (S : PresentedExpectedResponse F A E D P' R' V')
    (h g b e gift z x : F.M.Thing) (t : F.M.Time) (r : GiftMotive)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b z t)
    (benefit : S.gaveBenefit h e gift t r) (expectation : S.expectsThanks h e gift z t)
    (judgment : S.takesThisThanksAsMissing h e gift z x t) :
    F.Felt A E D h x t .sadness :=
  (F.III19Presented A E D P' R' V' h g b z x episode.operation t human finite hg own
    episode.body episode.occurs episode.openImage (S.expectedThanksIsLovedImage h e gift z t r benefit expectation)).2
    (S.disappointmentExcludesSameImage h e gift z x t expectation judgment)

end PresentedResponse

structure OppositionOfAffects (Z : Type) [LT Z] where
  effortsForSameConflict : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Z → Z → Prop
  influencePersists : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  endsPriorInfluence : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b43GreaterCounterEffortEndsPriorInfluence :
    ∀ (h e prior : F.M.Thing) (t : F.M.Time) (older stronger : Z),
      influencePersists h e prior t → effortsForSameConflict h e prior t older stronger →
      older < stronger → endsPriorInfluence h e prior t

/-- Two concurrently registered sad reactions are not by themselves
a numerical increase in hatred, nor are they the same reaction. -/
theorem III43AddedHatred (h e x y : F.M.Thing) (t : F.M.Time)
    (earlier : F.Felt A E D h x t .sadness) (response : F.Felt A E D h y t .sadness)
    (oldSource : E.attributesExternally h e x t) (newSource : E.attributesExternally h e y t)
    (distinct : x ≠ y) :
    ∃ a b, a ≠ b ∧ F.Felt A E D h a t .sadness ∧ F.Felt A E D h b t .sadness ∧
      E.attributesExternally h e a t ∧ E.attributesExternally h e b t :=
  ⟨x,y,distinct,earlier,response,oldSource,newSource⟩

theorem III43Suppressed {X Y Z : Type} [LT X] [LT Y] [LT Z]
    (O : OppositionOfAffects F Z) (h e old : F.M.Thing) (t : F.M.Time)
    (impact : X → Y) (effort : Y → Z)
    (impactStrict : ∀ a b, a < b → impact a < impact b)
    (effortStrict : ∀ a b, a < b → effort a < effort b)
    (still : O.influencePersists h e old t) {opp favorable : X}
    (sameConflict : O.effortsForSameConflict h e old t (effort (impact opp)) (effort (impact favorable)))
    (higher : opp < favorable) :
    O.endsPriorInfluence h e old t :=
  O.b43GreaterCounterEffortEndsPriorInfluence h e old t _ _ still sameConflict
    (III37 impact effort impactStrict effortStrict higher)

end EthicaClosed.ThroughIIIEmbodied
#print axioms EthicaClosed.ThroughIIIEmbodied.III42
#print axioms EthicaClosed.ThroughIIIEmbodied.III43AddedHatred
#print axioms EthicaClosed.ThroughIIIEmbodied.III43Suppressed
