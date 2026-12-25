import Ethica.Closed.SocialResponses
import Ethica.PartIII.Imitation

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
variable (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
variable (V : ImaginedFates F A E D P R) (U : SocialImageTransfer F A E D P R V)

inductive ImitatedKind | joy | sadness | desire

def ImitatedFeeling (h x : F.M.Thing) (t : F.M.Time) (k : ImitatedKind) : Prop :=
  match k with
  | .joy => F.Felt A E D h x t .joy
  | .sadness => F.Felt A E D h x t .sadness
  | .desire => E.experienced h x t ∧ E.Desire h x t

/-- Neutrality before the current episode, not the absence of the
very response being explained. The time order is the shared Part II
order; this does not assert that the episode is the first ever. -/
def NoEarlierLoveOrHate (h e : F.M.Thing) (t : F.M.Time) : Prop :=
  ∀ s, F.N.timeNoLater s t → s ≠ t →
    ¬ F.AffectiveOrientation A E D h e s .joy ∧
    ¬ F.AffectiveOrientation A E D h e s .sadness

structure EarlierScopedImitation where
  similarInThisOperation : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  depictsAffect : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Thing → F.M.Time → ImitatedKind → Prop
  responseOfSameKind : F.M.Thing → F.M.Operation → F.M.Idea → F.M.Thing → ImitatedKind → Prop
  similarOperationProvidesResponse :
    ∀ h b e o i y t k, similarInThisOperation b e o →
      F.N.occurrenceRepresentedBy i b o → A.content.ideaInvolvesBodyNature i b →
      A.content.ideaInvolvesBodyNature i e → depictsAffect h i e y t k →
      ∃ x, responseOfSameKind b o i x k
  neutralObserverFeelsSameKind :
    ∀ h b e o i x t k, F.N.directMindObject h b →
      F.NoEarlierLoveOrHate A E D h e t →
      F.N.perceivesOccurrenceIdea h i → A.imagination.presentsAsHere h e i t →
      responseOfSameKind b o i x k → F.ImitatedFeeling A E D h x t k
  depictsCause : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Thing → F.M.Time → Prop
  attributedCauseInSameImage :
    ∀ h b e o i y x z t k, F.NoEarlierLoveOrHate A E D h z t →
      depictsCause h i e z t → depictsAffect h i e y t k →
      responseOfSameKind b o i x k → F.ImitatedFeeling A E D h x t k →
      E.attributesExternally h z x t

variable (J : EarlierScopedImitation F A E D)

theorem III27AtEarlierNeutrality (h g b e y : F.M.Thing) (o : F.M.Operation) (t : F.M.Time) (k : ImitatedKind)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : J.similarInThisOperation b e o) (neutral : F.NoEarlierLoveOrHate A E D h e t)
    (represented : ∀ i, F.N.occurrenceRepresentedBy i b o →
       A.imagination.presentsAsHere h e i t → J.depictsAffect h i e y t k) :
    ∃ i x, F.N.occurrenceRepresentedBy i b o ∧ A.imagination.presentsAsHere h e i t ∧
       J.responseOfSameKind b o i x k ∧ F.ImitatedFeeling A E D h x t k := by
  have joint := A.replay.b17OccurringAffectionUsesJointNature b e o t affects
  obtain ⟨i,rep,_,_,seen,inner,outer⟩ := F.C.II16Perceived A h g b e human actual hg own body o joint
  have here := A.replay.b17UnblockedInvolvingPerceptPresentsAsHere h b e o i t own affects unblocked seen rep outer
  obtain ⟨x,same⟩ := J.similarOperationProvidesResponse h b e o i y t k similar rep inner outer (represented i rep here)
  exact ⟨i,x,rep,here,same,J.neutralObserverFeelsSameKind h b e o i x t k own neutral seen here same⟩

theorem imitatedJoyAttributedOnSameImage (h b e y x z : F.M.Thing) (o : F.M.Operation)
    (i : F.M.Idea) (t : F.M.Time)
    (neutralCause : F.NoEarlierLoveOrHate A E D h z t)
    (cause : J.depictsCause h i e z t) (depicted : J.depictsAffect h i e y t .joy)
    (same : J.responseOfSameKind b o i x .joy) (felt : F.ImitatedFeeling A E D h x t .joy) :
    F.AffectiveOrientation A E D h z t .joy :=
  ⟨x,felt,J.attributedCauseInSameImage h b e o i y x z t .joy neutralCause cause depicted same felt⟩

theorem III27c1JoyAtEarlierNeutrality (h g b e y z : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : J.similarInThisOperation b e o) (neutral : F.NoEarlierLoveOrHate A E D h e t)
    (neutralCause : F.NoEarlierLoveOrHate A E D h z t)
    (represented : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      J.depictsAffect h i e y t .joy ∧ J.depictsCause h i e z t) :
    F.AffectiveOrientation A E D h z t .joy := by
  obtain ⟨i,x,rep,here,same,felt⟩ := F.III27AtEarlierNeutrality A E D J h g b e y o t .joy human actual
    hg own body affects unblocked similar neutral (fun i rep here => (represented i rep here).1)
  have bridges := represented i rep here
  exact F.imitatedJoyAttributedOnSameImage A E D J h b e y x z o i t neutralCause bridges.2 bridges.1 same felt

structure ImitationConditions where
  similarBodies : F.M.Thing → F.M.Thing → Prop
  neutralToward : F.M.Thing → F.M.Thing → F.M.Time → Prop
  depictsAffect : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Thing → F.M.Time → ImitatedKind → Prop
  responseOfSameKind : F.M.Thing → F.M.Idea → F.M.Thing → ImitatedKind → Prop
  b27SimilarityPreservesRepresentedKind :
    ∀ h b e i y t k, similarBodies b e → A.content.ideaInvolvesBodyNature i b →
      A.content.ideaInvolvesBodyNature i e → depictsAffect h i e y t k →
      ∃ x, responseOfSameKind b i x k
  b27ResponseIsExperiencedByNeutralObserver :
    ∀ h b e i x t k, F.N.directMindObject h b → neutralToward h e t →
      F.N.perceivesOccurrenceIdea h i → A.imagination.presentsAsHere h e i t →
      responseOfSameKind b i x k → F.ImitatedFeeling A E D h x t k
  depictsCauseOnSameImage : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b27c1CauseCarriesToImitatedAffect :
    ∀ h b i e y x z t k, neutralToward h z t → depictsCauseOnSameImage h i e z t →
      depictsAffect h i e y t k → responseOfSameKind b i x k →
      U.depictsThroughCause h e x z t

variable (K : ImitationConditions F A E D P R V U)

/-- The two bodily natures and the subsequent presentation are
carried by one and the same idea of the occurrence. -/
theorem III27 (h g b e y : F.M.Thing) (o : F.M.Operation) (t : F.M.Time) (k : ImitatedKind)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : K.similarBodies b e) (neutral : K.neutralToward h e t)
    (represented : ∀ i, F.N.occurrenceRepresentedBy i b o →
      A.imagination.presentsAsHere h e i t → K.depictsAffect h i e y t k) :
    ∃ i x, F.N.occurrenceRepresentedBy i b o ∧ A.imagination.presentsAsHere h e i t ∧
      K.responseOfSameKind b i x k ∧ F.ImitatedFeeling A E D h x t k := by
  have joint := A.replay.b17OccurringAffectionUsesJointNature b e o t affects
  obtain ⟨i,rep,_,_,seen,inner,outer⟩ := F.C.II16Perceived A h g b e human actual hg own body o joint
  have image := A.replay.b17UnblockedInvolvingPerceptPresentsAsHere h b e o i t
    own affects unblocked seen rep outer
  obtain ⟨x,same⟩ := K.b27SimilarityPreservesRepresentedKind h b e i y t k similar inner outer
    (represented i rep image)
  exact ⟨i,x,rep,image,same,K.b27ResponseIsExperiencedByNeutralObserver h b e i x t k own neutral seen image same⟩

theorem III27c1Attribution (h b e y x z : F.M.Thing) (i : F.M.Idea) (t : F.M.Time)
    (neutralCause : K.neutralToward h z t) (cause : K.depictsCauseOnSameImage h i e z t) :
    (K.depictsAffect h i e y t .joy → K.responseOfSameKind b i x .joy → F.ImitatedFeeling A E D h x t .joy →
      F.AffectiveOrientation A E D h z t .joy) ∧
    (K.depictsAffect h i e y t .sadness → K.responseOfSameKind b i x .sadness →
      F.ImitatedFeeling A E D h x t .sadness → F.AffectiveOrientation A E D h z t .sadness) :=
  ⟨fun named same felt => F.socialExternalAttribution A E D P R V U h e x z t .joy
    (K.b27c1CauseCarriesToImitatedAffect h b i e y x z t .joy neutralCause cause named same) felt,
   fun named same felt => F.socialExternalAttribution A E D P R V U h e x z t .sadness
    (K.b27c1CauseCarriesToImitatedAffect h b i e y x z t .sadness neutralCause cause named same) felt⟩

theorem III27c1 (h g b e y z : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : K.similarBodies b e) (neutral : K.neutralToward h e t)
    (neutralCause : K.neutralToward h z t)
    (cause : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      K.depictsCauseOnSameImage h i e z t) :
    ( (∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
        K.depictsAffect h i e y t .joy) → F.AffectiveOrientation A E D h z t .joy) ∧
    ( (∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
        K.depictsAffect h i e y t .sadness) → F.AffectiveOrientation A E D h z t .sadness) := by
  constructor
  · intro joy
    obtain ⟨i,x,rep,here,same,felt⟩ :=
      F.III27 A E D P R V U K h g b e y o t .joy human actual hg own body affects unblocked similar neutral joy
    exact (F.III27c1Attribution A E D P R V U K h b e y x z i t neutralCause (cause i rep here)).1 (joy i rep here) same felt
  · intro sad
    obtain ⟨i,x,rep,here,same,felt⟩ :=
      F.III27 A E D P R V U K h g b e y o t .sadness human actual hg own body affects unblocked similar neutral sad
    exact (F.III27c1Attribution A E D P R V U K h b e y x z i t neutralCause (cause i rep here)).2 (sad i rep here) same felt

theorem III27c2 (B : OpposingExclusion F A E D P R V) (h g b e x : F.M.Thing)
    (o : F.M.Operation) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (compassion : F.Felt A E D h x t .sadness) :
    ¬ (F.AffectiveOrientation A E D h e t .sadness ∧ U.depictsSadness .exclude h e x t) := by
  rintro ⟨hate,depiction⟩
  have contrary := (F.III23Direction A E D P R V U B h g b e x o t
    human finite hg own body affects unblocked hate).1 depiction
  exact Direction.noConfusion (contrary.2.symm.trans compassion.2)

structure CompassionateEffort where
  connectsCauseOfDistress : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  aimsToRelieve : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b27c3SameCauseHindersObserver :
    ∀ h b e y x t, F.N.directMindObject h b → connectsCauseOfDistress h e y x t →
      F.Felt A E D h x t .sadness → F.affect.impedesExercise y b
  b27c3ExcludingDistressSourceMeansSeekingRelief :
    ∀ h e y x d t, connectsCauseOfDistress h e y x t →
      R.contraryPresentation d y → R.seeksCounterimage h d t → aimsToRelieve h e y t

theorem III27c3 (Q : CompassionateEffort F A E D P R)
    (h g b e y x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body y)
    (affects : A.imagination.affectAt b y o t) (unblocked : ¬ A.imagination.blocksPresence h y t)
    (compassion : F.Felt A E D h x t .sadness)
    (relation : Q.connectsCauseOfDistress h e y x t) :
    ∃ d, R.contraryPresentation d y ∧ R.seeksCounterimage h d t ∧ Q.aimsToRelieve h e y t := by
  have causeAffectsObserver := Q.b27c3SameCauseHindersObserver h b e y x t own relation compassion
  obtain ⟨d,opposite,seeks,_⟩ := F.III13 A P R h g b y o t t human finite hg own body
    affects unblocked (.inr causeAffectsObserver)
  exact ⟨d,opposite,seeks,Q.b27c3ExcludingDistressSourceMeansSeekingRelief h e y x d t relation opposite seeks⟩


theorem III27c3FromImitation (Q : CompassionateEffort F A E D P R)
    (h g b e y a : F.M.Thing) (oe oy : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e) (causeBody : F.N.Body y)
    (affects : A.imagination.affectAt b e oe t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (causeAffects : A.imagination.affectAt b y oy t) (causeOpen : ¬ A.imagination.blocksPresence h y t)
    (similar : K.similarBodies b e) (neutral : K.neutralToward h e t)
    (represented : ∀ i, F.N.occurrenceRepresentedBy i b oe → A.imagination.presentsAsHere h e i t →
      K.depictsAffect h i e a t .sadness)
    (connected : ∀ i x, F.N.occurrenceRepresentedBy i b oe →
      K.responseOfSameKind b i x .sadness → Q.connectsCauseOfDistress h e y x t) :
    ∃ x d, F.Felt A E D h x t .sadness ∧ R.contraryPresentation d y ∧
      R.seeksCounterimage h d t ∧ Q.aimsToRelieve h e y t := by
  obtain ⟨i,x,rep,_,same,felt⟩ :=
    F.III27 A E D P R V U K h g b e a oe t .sadness human finite.1 hg own body affects unblocked similar neutral represented
  obtain ⟨d,contrary,seeks,relieves⟩ :=
    F.III27c3 A E D P R Q h g b e y x oy t human finite hg own causeBody causeAffects causeOpen
      felt (connected i x rep same)
  exact ⟨x,d,felt,contrary,seeks,relieves⟩

end EthicaClosed.ThroughIIIEmbodied

#print axioms EthicaClosed.ThroughIIIEmbodied.III27
#print axioms EthicaClosed.ThroughIIIEmbodied.III27c1
#print axioms EthicaClosed.ThroughIIIEmbodied.III27c2
#print axioms EthicaClosed.ThroughIIIEmbodied.III27c3
#print axioms EthicaClosed.ThroughIIIEmbodied.III27c3FromImitation
