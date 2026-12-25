import Ethica.Closed.AssociatedAffects
import Ethica.PartIII.TemporalAffect

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied)
variable (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination)
variable (D : AffectAttribution F A E)

/-- Temporal labels are not occurrence times. Both presentations in
the comparison occur at the same actual time and use the same idea. -/
structure TemporalImageCore where
  dated : F.M.Thing → F.M.Idea → F.M.Time → TimeReference → Prop
  isolated : F.M.Thing → F.M.Idea → F.M.Time → TimeReference → Prop
  bodilyAspect : F.M.Idea → TimeReference → F.M.Operation
  affectOf : F.M.Thing → F.M.Operation → F.M.Time → F.M.Thing
  b18IsolatedAspectTracksSameOccurrence :
    ∀ h b e o i t (r : TimeReference), F.N.occurrenceRepresentedBy i b o →
      A.imagination.presentsAsHere h e i t → dated h i t r → isolated h i t r →
      bodilyAspect i r = o

theorem III18 (V : TemporalImageCore F A) (h g b e : F.M.Thing)
    (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t) :
    ∃ i, F.N.occurrenceRepresentedBy i b o ∧ F.M.Exists (F.N.ideaMode i) ∧
      F.N.perceivesOccurrenceIdea h i ∧ A.imagination.presentsAsHere h e i t ∧
      ∀ r q, V.dated h i t r → V.isolated h i t r → V.dated h i t q → V.isolated h i t q →
        V.bodilyAspect i r = V.bodilyAspect i q ∧
        V.affectOf h (V.bodilyAspect i r) t = V.affectOf h (V.bodilyAspect i q) t := by
  obtain ⟨i,rep,live,seen,here⟩ := F.C.II17 A h g b e human actual hg own body o t affects unblocked
  refine ⟨i,rep,live,seen,here,?_⟩
  intro r q dr ir dq iq
  have same := (V.b18IsolatedAspectTracksSameOccurrence h b e o i t r rep here dr ir).trans
    (V.b18IsolatedAspectTracksSameOccurrence h b e o i t q rep here dq iq).symm
  exact ⟨same,congrArg (fun op => V.affectOf h op t) same⟩

/-- The date attributed to the object is not the time of the
occurrence. An isolated reading selects a component of this exact
human/body/object/operation/time/idea episode. -/
structure DatedEpisodeView {T O K I : Type}
    (_h _b _e : T) (o : O) (_t : K) (_i : I) where
  reference : TimeReference
  component : O
  sameOperation : component = o
  doubt : Prop

/-- The rule is indexed by the actual episode. Equality of the
image's contribution does not identify the total affect or the doubt. -/
theorem III18EpisodeContribution {T O K I R : Type}
    {h b e : T} {o : O} {t : K} {i : I}
    (v w : DatedEpisodeView h b e o t i)
    (contribution : T → T → T → O → K → I → R) :
    v.component = w.component ∧
    contribution h b e v.component t i = contribution h b e w.component t i := by
  have same := v.sameOperation.trans w.sameOperation.symm
  exact ⟨same,congrArg (fun op => contribution h b e op t i) same⟩

/-- Fixing an image component does not fix the time-conditioned
doubt accompanying it. This witnesses the purely logical distinction. -/
theorem sameImageWithDifferentDoubt :
    ∃ component : TimeReference → Bool, ∃ doubt : TimeReference → Prop,
      component .present = component .future ∧ ¬ doubt .present ∧ doubt .future := by
  exact ⟨fun _ => true, fun r => r = .future, rfl, TimeReference.noConfusion, rfl⟩

/-- Scope of a response to the same imagined fate. The response
token is not the image or the outcome itself. -/
inductive FateStance | protect | exclude

structure PresentedFateLaws (P : QualitativeParallelPower F) (R : PresentedImageEffort F A P) where
  preservedImage : FateStance → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  destroyedImage : FateStance → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  aidsEffort : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  hindersEffort : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b19LovedImageSupportsThinking :
    ∀ h e i t, F.N.perceivesOccurrenceIdea h i →
      A.imagination.presentsAsHere h e i t → F.AffectiveOrientation A E D h e t .joy →
      P.supportsThinking i h
  b19PreservingImageSupportsTendency :
    ∀ h e x t, R.tendsTowardImage h e t → preservedImage .protect h e x t → aidsEffort h e x t
  b19DestructiveImageOpposesTendency :
    ∀ h e x t, R.tendsTowardImage h e t → destroyedImage .protect h e x t → hindersEffort h e x t
  b20HatedImageRestrictsThinking :
    ∀ h e i t, F.N.perceivesOccurrenceIdea h i →
      A.imagination.presentsAsHere h e i t → F.AffectiveOrientation A E D h e t .sadness →
      P.restrictsThinking i h
  b20DestructiveImageSupportsExclusion :
    ∀ h e d x t, R.contraryPresentation d e → R.seeksCounterimage h d t →
      destroyedImage .exclude h e x t → aidsEffort h e x t
  b19AidClassifiesAsJoy :
    ∀ h e x t, aidsEffort h e x t → F.Felt A E D h x t .joy
  b19ImpedimentClassifiesAsSadness :
    ∀ h e x t, hindersEffort h e x t → F.Felt A E D h x t .sadness

section Presented
variable (P : QualitativeParallelPower F) (R : PresentedImageEffort F A P)
variable (V : PresentedFateLaws F A E D P R)

include V in
/-- The current presentation, not the external object taken as
an actual bodily cause, carries the aid from love to imagination. -/
theorem lovedPresentedImageEffort (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (love : F.AffectiveOrientation A E D h e t .joy) :
    R.tendsTowardImage h e t := by
  obtain ⟨i,_,_,seen,presentation⟩ :=
    F.C.II17 A h g b e human finite.1 hg own body o t affects unblocked
  exact R.favorablePresentationExercisesEffort h e i t t (F.persistence.III06 h finite)
    seen presentation (.inr (V.b19LovedImageSupportsThinking h e i t seen presentation love))

include V in
theorem hatedPresentedImageEffort (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (hate : F.AffectiveOrientation A E D h e t .sadness) :
    ∃ d, R.contraryPresentation d e ∧ R.seeksCounterimage h d t := by
  obtain ⟨i,_,_,seen,presentation⟩ :=
    F.C.II17 A h g b e human finite.1 hg own body o t affects unblocked
  have restricts : F.MentalLoss P h i t t :=
    .inr (V.b20HatedImageRestrictsThinking h e i t seen presentation hate)
  obtain ⟨d,contrary⟩ := R.harmfulPresentationAdmitsCounterimage h e i t t seen presentation restricts
  exact ⟨d,contrary,R.harmfulPresentationExercisesEffort h d e i t t (F.persistence.III06 h finite)
    seen presentation restricts contrary (R.counterimageWouldBlockPresentation h d e t contrary)⟩

theorem III19Presented (h g b e x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (love : F.AffectiveOrientation A E D h e t .joy) :
    (V.preservedImage .protect h e x t → F.Felt A E D h x t .joy) ∧
    (V.destroyedImage .protect h e x t → F.Felt A E D h x t .sadness) := by
  have effort := F.lovedPresentedImageEffort A E D P R V h g b e o t human finite hg own body affects unblocked love
  exact ⟨fun keeps => V.b19AidClassifiesAsJoy h e x t (V.b19PreservingImageSupportsTendency h e x t effort keeps),
    fun loss => V.b19ImpedimentClassifiesAsSadness h e x t (V.b19DestructiveImageOpposesTendency h e x t effort loss)⟩

theorem III20Presented (h g b e x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (hate : F.AffectiveOrientation A E D h e t .sadness) (loss : V.destroyedImage .exclude h e x t) :
    F.Felt A E D h x t .joy := by
  obtain ⟨d,contrary,effort⟩ := F.hatedPresentedImageEffort A E D P R V h g b e o t human finite hg own body affects unblocked hate
  exact V.b19AidClassifiesAsJoy h e x t (V.b20DestructiveImageSupportsExclusion h e d x t contrary effort loss)


end Presented

section PresentedSocial

variable (P : QualitativeParallelPower F) (R : PresentedImageEffort F A P)
  (V : PresentedFateLaws F A E D P R)

/-- Depiction and attribution for the selected presentation. No
    global identity between the ideatum and a bodily modification
    is required by this interface. -/
structure PresentedSocialImageTransfer where
  depictsJoy : FateStance → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  depictsSadness : FateStance → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  depictsThroughCause : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b21JoyOfOtherFiguresAsPreservation :
    ∀ stance h e x t, depictsJoy stance h e x t → V.preservedImage stance h e x t
  b21SadnessOfOtherFiguresAsDestruction :
    ∀ stance h e x t, depictsSadness stance h e x t → V.destroyedImage stance h e x t
  b22CauseAppearsWithOwnAffect :
    ∀ h e x z t k, depictsThroughCause h e x z t → F.Felt A E D h x t k →
      E.attributesExternally h z x t

variable (U : PresentedSocialImageTransfer F A E D P R V)

/-- Transfer of affect direction. Nothing here transfers its magnitude. -/
theorem III21PresentedDirection (h g b e x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (love : F.AffectiveOrientation A E D h e t .joy) :
    (U.depictsJoy .protect h e x t → F.Felt A E D h x t .joy) ∧
    (U.depictsSadness .protect h e x t → F.Felt A E D h x t .sadness) := by
  obtain ⟨preserved,destroyed⟩ := F.III19Presented A E D P R V h g b e x o t human finite hg own body affects unblocked love
  exact ⟨preserved ∘ U.b21JoyOfOtherFiguresAsPreservation .protect h e x t,
    destroyed ∘ U.b21SadnessOfOtherFiguresAsDestruction .protect h e x t⟩


/-- The attribution step of III.22 is independent of how the affect
was generated; it is also the step used by the reference in III.24. -/
theorem presentedSocialExternalAttribution (h e x z : F.M.Thing) (t : F.M.Time) (k : Direction)
    (cause : U.depictsThroughCause h e x z t) (felt : F.Felt A E D h x t k) :
    F.AffectiveOrientation A E D h z t k :=
  ⟨x,felt,U.b22CauseAppearsWithOwnAffect h e x z t k cause felt⟩

theorem III22Presented (h g b e x z : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (love : F.AffectiveOrientation A E D h e t .joy)
    (cause : U.depictsThroughCause h e x z t) :
    (U.depictsJoy .protect h e x t → F.AffectiveOrientation A E D h z t .joy) ∧
    (U.depictsSadness .protect h e x t → F.AffectiveOrientation A E D h z t .sadness) := by
  obtain ⟨positive,negative⟩ := F.III21PresentedDirection A E D P R V U h g b e x o t human finite hg own body affects unblocked love
  exact ⟨F.presentedSocialExternalAttribution A E D P R V U h e x z t .joy cause ∘ positive,
    F.presentedSocialExternalAttribution A E D P R V U h e x z t .sadness cause ∘ negative⟩

end PresentedSocial

variable (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
abbrev ImaginedFates := PresentedFateLaws F A E D P R.toPresentedImageEffort
variable (V : ImaginedFates F A E D P R)

include V in
/-- The current presentation, not the external object taken as
an actual bodily cause, carries the aid from love to imagination. -/
theorem lovedImageEffort (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (love : F.AffectiveOrientation A E D h e t .joy) :
    R.tendsTowardImage h e t :=
  F.lovedPresentedImageEffort A E D P R.toPresentedImageEffort V h g b e o t human finite hg own body affects unblocked love

include V in
theorem hatedImageEffort (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (hate : F.AffectiveOrientation A E D h e t .sadness) :
    ∃ d, R.contraryPresentation d e ∧ R.seeksCounterimage h d t :=
  F.hatedPresentedImageEffort A E D P R.toPresentedImageEffort V h g b e o t human finite hg own body affects unblocked hate

theorem III19 (h g b e x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (love : F.AffectiveOrientation A E D h e t .joy) :
    (V.preservedImage .protect h e x t → F.Felt A E D h x t .joy) ∧
    (V.destroyedImage .protect h e x t → F.Felt A E D h x t .sadness) :=
  F.III19Presented A E D P R.toPresentedImageEffort V h g b e x o t human finite hg own body affects unblocked love

theorem III20 (h g b e x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (hate : F.AffectiveOrientation A E D h e t .sadness) (loss : V.destroyedImage .exclude h e x t) :
    F.Felt A E D h x t .joy :=
  F.III20Presented A E D P R.toPresentedImageEffort V h g b e x o t human finite hg own body affects unblocked hate loss


structure SocialImageTransfer where
  depictsJoy : FateStance → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  depictsSadness : FateStance → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  depictsThroughCause : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b21JoyOfOtherFiguresAsPreservation :
    ∀ stance h e x t, depictsJoy stance h e x t → V.preservedImage stance h e x t
  b21SadnessOfOtherFiguresAsDestruction :
    ∀ stance h e x t, depictsSadness stance h e x t → V.destroyedImage stance h e x t
  b22CauseAppearsWithOwnAffect :
    ∀ h e x z t k, depictsThroughCause h e x z t → F.Felt A E D h x t k →
      E.attributesExternally h z x t

variable (U : SocialImageTransfer F A E D P R V)

/-- Transfer of affect direction. Nothing here transfers its magnitude. -/
theorem III21Direction (h g b e x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (love : F.AffectiveOrientation A E D h e t .joy) :
    (U.depictsJoy .protect h e x t → F.Felt A E D h x t .joy) ∧
    (U.depictsSadness .protect h e x t → F.Felt A E D h x t .sadness) := by
  obtain ⟨preserved,destroyed⟩ := F.III19 A E D P R V h g b e x o t human finite hg own body affects unblocked love
  exact ⟨preserved ∘ U.b21JoyOfOtherFiguresAsPreservation .protect h e x t,
    destroyed ∘ U.b21SadnessOfOtherFiguresAsDestruction .protect h e x t⟩


/-- The attribution step of III.22 is independent of how the affect
was generated; it is also the step used by the reference in III.24. -/
theorem socialExternalAttribution (h e x z : F.M.Thing) (t : F.M.Time) (k : Direction)
    (cause : U.depictsThroughCause h e x z t) (felt : F.Felt A E D h x t k) :
    F.AffectiveOrientation A E D h z t k :=
  ⟨x,felt,U.b22CauseAppearsWithOwnAffect h e x z t k cause felt⟩

theorem III22 (h g b e x z : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (love : F.AffectiveOrientation A E D h e t .joy)
    (cause : U.depictsThroughCause h e x z t) :
    (U.depictsJoy .protect h e x t → F.AffectiveOrientation A E D h z t .joy) ∧
    (U.depictsSadness .protect h e x t → F.AffectiveOrientation A E D h z t .sadness) := by
  obtain ⟨positive,negative⟩ := F.III21Direction A E D P R V U h g b e x o t human finite hg own body affects unblocked love
  exact ⟨F.socialExternalAttribution A E D P R V U h e x z t .joy cause ∘ positive,
    F.socialExternalAttribution A E D P R V U h e x z t .sadness cause ∘ negative⟩

end EthicaClosed.ThroughIIIEmbodied

#print axioms EthicaClosed.ThroughIIIEmbodied.III18
#print axioms EthicaClosed.ThroughIIIEmbodied.sameImageWithDifferentDoubt
#print axioms EthicaClosed.ThroughIIIEmbodied.III19
#print axioms EthicaClosed.ThroughIIIEmbodied.III20
#print axioms EthicaClosed.ThroughIIIEmbodied.III21Direction
#print axioms EthicaClosed.ThroughIIIEmbodied.III22
