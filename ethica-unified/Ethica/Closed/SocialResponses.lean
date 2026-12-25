import Ethica.Closed.TemporalImages
import Ethica.PartIII.SocialResponse

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
section PresentedSocial

variable (P : QualitativeParallelPower F) (R : PresentedImageEffort F A P)
  (V : PresentedFateLaws F A E D P R) (U : PresentedSocialImageTransfer F A E D P R V)

/-- The preserved image runs against the very effort of excluding
the hated object, not against every possible effort in the mind. -/
structure PresentedOpposingExclusion : Prop where
  b23PreservedImageHindersExclusion :
    ∀ h e d x t, R.contraryPresentation d e → R.seeksCounterimage h d t →
      V.preservedImage .exclude h e x t → V.hindersEffort h e x t

theorem III23PresentedDirection (B : PresentedOpposingExclusion F A E D P R V) (h g b e x : F.M.Thing)
    (o : F.M.Operation) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (hate : F.AffectiveOrientation A E D h e t .sadness) :
    (U.depictsSadness .exclude h e x t → F.Felt A E D h x t .joy) ∧
    (U.depictsJoy .exclude h e x t → F.Felt A E D h x t .sadness) := by
  obtain ⟨d,contrary,seeks⟩ := F.hatedPresentedImageEffort A E D P R V h g b e o t human finite hg own body affects unblocked hate
  exact ⟨F.III20Presented A E D P R V h g b e x o t human finite hg own body affects unblocked hate ∘
    U.b21SadnessOfOtherFiguresAsDestruction .exclude h e x t,
    fun img => V.b19ImpedimentClassifiesAsSadness h e x t
      (B.b23PreservedImageHindersExclusion h e d x t contrary seeks (U.b21JoyOfOtherFiguresAsPreservation .exclude h e x t img))⟩

theorem III24Presented (B : PresentedOpposingExclusion F A E D P R V) (h g b e x z : F.M.Thing)
    (o : F.M.Operation) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (hate : F.AffectiveOrientation A E D h e t .sadness) (cause : U.depictsThroughCause h e x z t) :
    (U.depictsJoy .exclude h e x t → F.AffectiveOrientation A E D h z t .sadness) ∧
    (U.depictsSadness .exclude h e x t → F.AffectiveOrientation A E D h z t .joy) := by
  obtain ⟨positive,negative⟩ := F.III23PresentedDirection A E D P R V U B h g b e x o t human finite hg own body affects unblocked hate
  exact ⟨F.presentedSocialExternalAttribution A E D P R V U h e x z t .sadness cause ∘ negative,
    F.presentedSocialExternalAttribution A E D P R V U h e x z t .joy cause ∘ positive⟩

end PresentedSocial

variable (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
variable (V : ImaginedFates F A E D P R) (U : SocialImageTransfer F A E D P R V)

/-- The preserved image runs against the very effort of excluding
the hated object, not against every possible effort in the mind. -/
structure OpposingExclusion : Prop where
  b23PreservedImageHindersExclusion :
    ∀ h e d x t, R.contraryPresentation d e → R.seeksCounterimage h d t →
      V.preservedImage .exclude h e x t → V.hindersEffort h e x t

theorem III23Direction (B : OpposingExclusion F A E D P R V) (h g b e x : F.M.Thing)
    (o : F.M.Operation) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (hate : F.AffectiveOrientation A E D h e t .sadness) :
    (U.depictsSadness .exclude h e x t → F.Felt A E D h x t .joy) ∧
    (U.depictsJoy .exclude h e x t → F.Felt A E D h x t .sadness) := by
  obtain ⟨d,contrary,seeks⟩ := F.hatedImageEffort A E D P R V h g b e o t human finite hg own body affects unblocked hate
  exact ⟨F.III20 A E D P R V h g b e x o t human finite hg own body affects unblocked hate ∘
    U.b21SadnessOfOtherFiguresAsDestruction .exclude h e x t,
    fun img => V.b19ImpedimentClassifiesAsSadness h e x t
      (B.b23PreservedImageHindersExclusion h e d x t contrary seeks (U.b21JoyOfOtherFiguresAsPreservation .exclude h e x t img))⟩

theorem III24 (B : OpposingExclusion F A E D P R V) (h g b e x z : F.M.Thing)
    (o : F.M.Operation) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (hate : F.AffectiveOrientation A E D h e t .sadness) (cause : U.depictsThroughCause h e x z t) :
    (U.depictsJoy .exclude h e x t → F.AffectiveOrientation A E D h z t .sadness) ∧
    (U.depictsSadness .exclude h e x t → F.AffectiveOrientation A E D h z t .joy) := by
  obtain ⟨positive,negative⟩ := F.III23Direction A E D P R V U B h g b e x o t human finite hg own body affects unblocked hate
  exact ⟨F.socialExternalAttribution A E D P R V U h e x z t .sadness cause ∘ negative,
    F.socialExternalAttribution A E D P R V U h e x z t .joy cause ∘ positive⟩

/-- The counterexample from the numerical reading also defeats a
claim of purely order-theoretic consequence from valence alone.
The comparison here concerns strict order only, not equality or
proportionality of any proposed numerical intensity. -/
theorem responseOrderNotASignConsequence :
    ∃ greaterInput greaterResponse : Bool → Bool → Prop,
      (∀ x y, greaterInput x y → ¬ greaterInput y x) ∧
      (∀ x y, greaterResponse x y → ¬ greaterResponse y x) ∧
      greaterInput true false ∧ greaterResponse false true :=
  let ⟨stimulus,response,input,_,output⟩ := EthicaPartIII.correctValenceDoesNotForceMagnitudeOrder
  ⟨fun x y => stimulus y < stimulus x, fun x y => response y < response x,
    fun _ _ h => Nat.lt_asymm h, fun _ _ h j => Int.lt_irrefl _ (Int.lt_trans h j), input, output⟩


/-- An occurrent image of x, with its own bodily occurrence. It is
not enough that the different target e is already perceived. -/
structure PresentImageEpisode (h b x : F.M.Thing) (t : F.M.Time) where
  operation : F.M.Operation
  body : F.N.Body x
  occurs : A.imagination.affectAt b x operation t
  openImage : ¬ A.imagination.blocksPresence h x t

section PredicatedPresentation

variable (P' : QualitativeParallelPower F) (R' : PresentedImageEffort F A P')
  (V' : PresentedFateLaws F A E D P' R') (U' : PresentedSocialImageTransfer F A E D P' R' V')

/-- The signed response token x is distinct in role from the content u
that is predicated of e. The added bridge concerns the same perceptual
occurrence, not an arbitrary bodily cause of the observer's response. -/
structure PredicatedPresentationEffort where
  pairedPresentation : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing →
    F.M.Operation → F.M.Time → Prop
  affirmsOf : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  rejectsOf : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  favorable : ∀ h b e u x o i t, pairedPresentation h e u x o t →
    F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h u i t →
    F.Felt A E D h x t .joy → F.MentalGain P' h i t t
  harmful : ∀ h b e u x o i t, pairedPresentation h e u x o t →
    F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h u i t →
    F.Felt A E D h x t .sadness → F.MentalLoss P' h i t t
  seeksAsAffirmativeEffort : ∀ h e u x o t, pairedPresentation h e u x o t →
    R'.tendsTowardImage h u t → affirmsOf h e u t
  avoidsAsNegativeEffort : ∀ h e u x o t, pairedPresentation h e u x o t →
    R'.avoidsImage h u t → rejectsOf h e u t

variable (K : PredicatedPresentationEffort F A E D P' R')

/-- The positive branch used by III.25 and by IV.49's self-praise
argument. It needs no hypothetical sadness or hated-object premise. -/
theorem affirmsFromPresentedJoy (h g b e u x : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b u t)
    (paired : K.pairedPresentation h e u x episode.operation t)
    (felt : F.Felt A E D h x t .joy) : K.affirmsOf h e u t := by
  obtain ⟨i,rep,_,seen,presentation⟩ := F.C.II17 A h g b u human finite.1 hg own
    episode.body episode.operation t episode.occurs episode.openImage
  have gain := K.favorable h b e u x episode.operation i t paired rep presentation felt
  exact K.seeksAsAffirmativeEffort h e u x episode.operation t paired
    (R'.favorablePresentationExercisesEffort h u i t t (F.persistence.III06 h finite) seen presentation gain)

theorem effortFromPresentedPredication (h g b e u x : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b u t)
    (paired : K.pairedPresentation h e u x episode.operation t) :
    (F.Felt A E D h x t .joy → K.affirmsOf h e u t) ∧
    (F.Felt A E D h x t .sadness → K.rejectsOf h e u t) := by
  refine ⟨F.affirmsFromPresentedJoy A E D P' R' K h g b e u x t human finite hg own episode paired,?_⟩
  intro felt
  obtain ⟨i,rep,_,seen,presentation⟩ := F.C.II17 A h g b u human finite.1 hg own
    episode.body episode.operation t episode.occurs episode.openImage
  have loss := K.harmful h b e u x episode.operation i t paired rep presentation felt
  obtain ⟨d,contra⟩ := R'.harmfulPresentationAdmitsCounterimage h u i t t seen presentation loss
  have seeks := R'.harmfulPresentationExercisesEffort h d u i t t (F.persistence.III06 h finite) seen presentation loss
    contra (R'.counterimageWouldBlockPresentation h d u t contra)
  exact K.avoidsAsNegativeEffort h e u x episode.operation t paired
    (R'.seekingExclusionCountsAsAvoidance h d u t contra seeks)

theorem III25Presented (h g b e u x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b u t)
    (paired : K.pairedPresentation h e u x episode.operation t)
    (selfOrLoved :
      (e = h ∧ (U'.depictsJoy .protect h e x t → F.Felt A E D h x t .joy) ∧
        (U'.depictsSadness .protect h e x t → F.Felt A E D h x t .sadness)) ∨
      (F.AffectiveOrientation A E D h e t .joy ∧ F.N.Body e ∧
        A.imagination.affectAt b e o t ∧ ¬ A.imagination.blocksPresence h e t)) :
    (U'.depictsJoy .protect h e x t → K.affirmsOf h e u t) ∧
    (U'.depictsSadness .protect h e x t → K.rejectsOf h e u t) := by
  have split := selfOrLoved.elim (fun self => self.2) (fun loved => by
    obtain ⟨love,body,affects,unblocked⟩ := loved
    exact F.III21PresentedDirection A E D P' R' V' U' h g b e x o t human finite hg own body affects unblocked love)
  obtain ⟨positive,negative⟩ :=
    F.effortFromPresentedPredication A E D P' R' K h g b e u x t human finite hg own episode paired
  exact ⟨positive ∘ split.1,negative ∘ split.2⟩

theorem III26Presented (B : PresentedOpposingExclusion F A E D P' R' V')
    (h g b e u x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (episode : PresentImageEpisode F A h b u t) (paired : K.pairedPresentation h e u x episode.operation t)
    (hate : F.AffectiveOrientation A E D h e t .sadness) :
    (U'.depictsSadness .exclude h e x t → K.affirmsOf h e u t) ∧
    (U'.depictsJoy .exclude h e x t → K.rejectsOf h e u t) := by
  obtain ⟨good,bad⟩ :=
    F.III23PresentedDirection A E D P' R' V' U' B h g b e x o t human finite hg own body affects unblocked hate
  obtain ⟨positive,negative⟩ :=
    F.effortFromPresentedPredication A E D P' R' K h g b e u x t human finite hg own episode paired
  exact ⟨positive ∘ good,negative ∘ bad⟩

end PredicatedPresentation

structure AssertiveImageEffort where
  predicatedOf : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  affirmsOf : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  rejectsOf : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b25JoyToSupport :
    ∀ h b x t, F.N.directMindObject h b → F.Felt A E D h x t .joy → F.affect.supportsExercise x b
  b25SadnessToImpediment :
    ∀ h b x t, F.N.directMindObject h b → F.Felt A E D h x t .sadness → F.affect.impedesExercise x b
  b25PresentationAsAffirmativeEffort :
    ∀ h e x t, predicatedOf h e x t → R.tendsTowardImage h x t → affirmsOf h e x t
  b25CounterimageAsNegativeEffort :
    ∀ h e x d t, predicatedOf h e x t → R.contraryPresentation d x → R.seeksCounterimage h d t → rejectsOf h e x t

variable (C : AssertiveImageEffort F A E D P R)

theorem effortFromPredicatedImage (h g b e x : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b x t) (predicated : C.predicatedOf h e x t) :
    (F.Felt A E D h x t .joy → C.affirmsOf h e x t) ∧
    (F.Felt A E D h x t .sadness → C.rejectsOf h e x t) := by
  constructor
  · intro feel
    have support := C.b25JoyToSupport h b x t own feel
    exact C.b25PresentationAsAffirmativeEffort h e x t predicated (F.III12 A P R h g b x episode.operation t t
      human finite hg own episode.body episode.occurs episode.openImage (.inr support))
  · intro feel
    have loss := C.b25SadnessToImpediment h b x t own feel
    obtain ⟨d,contrary,seeks,_⟩ := F.III13 A P R h g b x episode.operation t t
      human finite hg own episode.body episode.occurs episode.openImage (.inr loss)
    exact C.b25CounterimageAsNegativeEffort h e x d t predicated contrary seeks

theorem III25 (h g b e x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b x t)
    (predicated : C.predicatedOf h e x t)
    (selfOrLoved :
      (e = h ∧ (U.depictsJoy .protect h e x t → F.Felt A E D h x t .joy) ∧
        (U.depictsSadness .protect h e x t → F.Felt A E D h x t .sadness)) ∨
      (F.AffectiveOrientation A E D h e t .joy ∧ F.N.Body e ∧
        A.imagination.affectAt b e o t ∧ ¬ A.imagination.blocksPresence h e t)) :
    (U.depictsJoy .protect h e x t → C.affirmsOf h e x t) ∧
    (U.depictsSadness .protect h e x t → C.rejectsOf h e x t) := by
  have split := selfOrLoved.elim (fun self => self.2) (fun loved => by
    obtain ⟨love,body,affects,unblocked⟩ := loved
    exact F.III21Direction A E D P R V U h g b e x o t human finite hg own body affects unblocked love)
  obtain ⟨positive,negative⟩ := F.effortFromPredicatedImage A E D P R C h g b e x t human finite hg own episode predicated
  exact ⟨positive ∘ split.1,negative ∘ split.2⟩

theorem III26 (B : OpposingExclusion F A E D P R V) (h g b e x : F.M.Thing)
    (o : F.M.Operation) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (episode : PresentImageEpisode F A h b x t) (predicated : C.predicatedOf h e x t) (hate : F.AffectiveOrientation A E D h e t .sadness) :
    (U.depictsSadness .exclude h e x t → C.affirmsOf h e x t) ∧
    (U.depictsJoy .exclude h e x t → C.rejectsOf h e x t) := by
  obtain ⟨good,bad⟩ := F.III23Direction A E D P R V U B h g b e x o t human finite hg own body affects unblocked hate
  obtain ⟨positive,negative⟩ := F.effortFromPredicatedImage A E D P R C h g b e x t human finite hg own episode predicated
  exact ⟨positive ∘ good,negative ∘ bad⟩

end EthicaClosed.ThroughIIIEmbodied

#print axioms EthicaClosed.ThroughIIIEmbodied.III23Direction
#print axioms EthicaClosed.ThroughIIIEmbodied.III24
#print axioms EthicaClosed.ThroughIIIEmbodied.responseOrderNotASignConsequence
#print axioms EthicaClosed.ThroughIIIEmbodied.III25
#print axioms EthicaClosed.ThroughIIIEmbodied.III26
