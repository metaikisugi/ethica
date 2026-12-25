import Ethica.Closed.ScopedAgency
import Ethica.Closed.RationalCertainty
import Ethica.PartIII.ImaginativeEffort

namespace EthicaClosed

/-- A single carrier is shared definitionally throughout the proof.
This package needs the constitution data of part II and persistence
data of part III, without equating a body with its concept. -/
structure ThroughIIIEmbodied extends ThroughIIConstitution where
  affect : EthicaPartIII.Vocabulary toThroughIIConstitution.N
  conatus : EthicaPartIII.ConatusVocabulary affect
  conatusLaws : EthicaPartIII.ConatusVocabulary.ConatusBridges conatus
  duration : EthicaPartIII.PersistenceBridges conatus

namespace ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied)
abbrev C := F.toThroughIIConstitution
abbrev M := F.C.M
abbrev N := F.C.N

def persistence : ThroughIIIPersistence :=
  ⟨F.C.toThroughII,F.affect,F.conatus,F.conatusLaws,F.duration⟩

/-- Self-awareness of the effort is derived from the same finite
mind's existing perception and revised II.23, not assumed in the
form of a pre-verified self-knowledge theorem argument. -/
theorem III09 (A : ThroughIIConstitution.AffectionLayer F.C)
    (R : ThroughIIConstitution.ReflectionLayer F.C) (K : MetaperceptionBridges F.N R.links)
    (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
    (U : AwarenessBridges F.conatus) (h g b e : F.M.Thing) (o : F.M.Operation)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (joint : A.motion.jointlyDeterminesEffect b e o) (occurs : F.N.objectOccurrence b o) :
    (∀ i, F.N.perceivesOccurrenceIdea h i →
      (F.N.AdequateIdea i → U.tendsQuaIdea h i) ∧ (¬ F.N.AdequateIdea i → U.tendsQuaIdea h i)) ∧
    (∀ t, ¬ F.duration.intrinsicTerminationAt h t) ∧ U.awareOfPersistence h := by
  have profile := (F.persistence.III07 h finite).1
  obtain ⟨d,ownD,_,via,through⟩ := F.C.II23 A R K S h g human finite.1 hg
  obtain ⟨w,_,_,_,_,_,_,only,_⟩ := F.C.II13 h g human finite.1 hg
  have same : d = b := (only d ownD).trans (only b own).symm
  subst d
  have knows := through e o joint occurs
  refine ⟨fun i seen => U.b09EssenceProfilePersistsInBothKinds h i seen profile,
    (F.persistence.III08 h finite).1,?_⟩
  apply U.b09SelfAwarenessTransfersToEffort h profile
  intro x dx
  have eq : x = b := (only x dx).trans (only b own).symm
  exact eq.symm ▸ via knows

/-- Incompatibility of an actual destructive co-occurrence, not a
prohibition on imagining a danger or considering hypothetical death. -/
theorem III10 (U : BodilyExclusionBridges F.conatus) (h g : F.M.Thing)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g) :
    ∃ b j, F.N.directMindObject h b ∧ F.N.primaryIdeaFor j h ∧ F.M.ideatum j = .existence b ∧
      ∀ i, U.excludesExistence i b → ¬ F.N.perceivesOccurrenceIdea h i ∧ U.contraryToMind i h := by
  obtain ⟨b,j,_,_,primary,tag,own,_,_⟩ := F.C.II13 h g human finite.1 hg
  have profile := (F.persistence.III07 h finite).1
  refine ⟨b,j,own,primary,tag,?_⟩
  intro i exclude
  obtain ⟨d,target,kill⟩ := U.b10ExclusionHasDestroyingObject b i exclude
  exact ⟨fun seen => F.persistence.III05 d b kill (U.b10ScopedPerceptionWouldRequireCooccurrence h b i d own seen target),
    U.b10PrimaryIdeaAndEffortExplainOpposition h b j i primary tag profile exclude⟩

/-- Capacity changes are compared without assuming a common number
scale; even their direction is not a consequence of II.7 alone. -/
structure QualitativeParallelPower where
  bodyIncreases : F.M.Thing → F.M.Time → F.M.Time → Prop
  thinkingIncreases : F.M.Thing → F.M.Time → F.M.Time → Prop
  supportsThinking : F.M.Idea → F.M.Thing → Prop
  restrictsThinking : F.M.Idea → F.M.Thing → Prop
  alignedModificationPreservesDirection :
    ∀ h b e i j, F.N.directMindObject h b → F.N.primaryIdeaFor j h → F.M.ideatum j = .existence b →
      F.affect.isBodilyModificationOf e b → F.affect.ideaOfModification i e → F.N.ideaConnection i j →
      (∀ s t, bodyIncreases b s t → thinkingIncreases h s t) ∧
      (F.affect.supportsExercise e b → supportsThinking i h) ∧
      (F.affect.impedesExercise e b → restrictsThinking i h)

theorem III11 (P : QualitativeParallelPower F) (h b e : F.M.Thing) (i j : F.M.Idea)
    (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (rj : F.M.ideatum j = .existence b) (ri : F.M.ideatum i = .existence e)
    (modification : F.affect.isBodilyModificationOf e b) (idea : F.affect.ideaOfModification i e)
    (cause : F.M.causes e (.existence b)) :
    (∀ s t, P.bodyIncreases b s t → P.thinkingIncreases h s t) ∧
    (F.affect.supportsExercise e b → P.supportsThinking i h) ∧
    (F.affect.impedesExercise e b → P.restrictsThinking i h) :=
  P.alignedModificationPreservesDirection h b e i j own primary rj modification idea
    ((Extended.II07Tagged F.C.toThroughII.I F.C.toThroughII.II e (.existence b) i j ri rj).mp cause)

def MentalGain (P : QualitativeParallelPower F) (h : F.M.Thing) (i : F.M.Idea) (s t : F.M.Time) : Prop :=
  P.thinkingIncreases h s t ∨ P.supportsThinking i h

def MentalLoss (P : QualitativeParallelPower F) (h : F.M.Thing) (i : F.M.Idea) (s t : F.M.Time) : Prop :=
  P.thinkingIncreases h t s ∨ P.restrictsThinking i h

structure PresentedImageEffort (A : ThroughIIConstitution.AffectionLayer F.C)
    (P : QualitativeParallelPower F) where
  tendsTowardImage : F.M.Thing → F.M.Thing → F.M.Time → Prop
  seeksCounterimage : F.M.Thing → F.M.Thing → F.M.Time → Prop
  contraryPresentation : F.M.Thing → F.M.Thing → Prop
  avoidsImage : F.M.Thing → F.M.Thing → F.M.Time → Prop
  favorablePresentationExercisesEffort :
    ∀ h e i s t, F.conatus.tendsToPersist h → F.N.perceivesOccurrenceIdea h i →
      A.imagination.presentsAsHere h e i t → F.MentalGain P h i s t → tendsTowardImage h e t
  harmfulPresentationAdmitsCounterimage :
    ∀ h e i s t, F.N.perceivesOccurrenceIdea h i → A.imagination.presentsAsHere h e i t →
      F.MentalLoss P h i s t → ∃ d, contraryPresentation d e
  counterimageWouldBlockPresentation :
    ∀ h d e t, contraryPresentation d e → ImaginesAt A.humanBody A.imagination h d t →
      A.imagination.blocksPresence h e t
  harmfulPresentationExercisesEffort :
    ∀ h d e i s t, F.conatus.tendsToPersist h → F.N.perceivesOccurrenceIdea h i →
      A.imagination.presentsAsHere h e i t → F.MentalLoss P h i s t → contraryPresentation d e →
      (ImaginesAt A.humanBody A.imagination h d t → A.imagination.blocksPresence h e t) →
      seeksCounterimage h d t
  seekingExclusionCountsAsAvoidance :
    ∀ h d e t, contraryPresentation d e → seeksCounterimage h d t → avoidsImage h e t

/-- The global existence-target reconstruction is stronger than the
primitives needed to reason from an already presented image. -/
structure QualitativeImageEffort (A : ThroughIIConstitution.AffectionLayer F.C)
    (P : QualitativeParallelPower F) extends PresentedImageEffort F A P where
  imageStaysWithSameModification :
    ∀ h b e o i t, F.N.directMindObject h b → A.imagination.affectAt b e o t →
      F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      ∃ m, F.M.ideatum i = .existence m ∧ F.M.causes m (.existence b) ∧
        F.affect.isBodilyModificationOf m b ∧ F.affect.ideaOfModification i m ∧
        (F.affect.supportsExercise e b → F.affect.supportsExercise m b) ∧
        (F.affect.impedesExercise e b → F.affect.impedesExercise m b)

/-- The same actual perception comes from II.17 and is passed to
the comparative power lemma by its original occurrence relation. -/
theorem comparisonOfSameImage (A : ThroughIIConstitution.AffectionLayer F.C)
    (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
    (h g b e : F.M.Thing) (o : F.M.Operation) (s t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (external : F.N.Body e)
    (aff : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t) :
    ∃ i, F.N.perceivesOccurrenceIdea h i ∧ A.imagination.presentsAsHere h e i t ∧
      ((P.bodyIncreases b s t ∨ F.affect.supportsExercise e b) → F.MentalGain P h i s t) ∧
      ((P.bodyIncreases b t s ∨ F.affect.impedesExercise e b) → F.MentalLoss P h i s t) := by
  obtain ⟨b',j,_,_,primary,tag,_,only,_⟩ := F.C.II13 h g human finite.1 hg
  have same := only b own
  have rj : F.M.ideatum j = .existence b := same.symm ▸ tag
  obtain ⟨i,rep,_,seen,here⟩ := F.C.II17 A h g b e human finite.1 hg own external o t aff unblocked
  obtain ⟨m,ri,edge,change,idea,helps,hinders⟩ :=
    R.imageStaysWithSameModification h b e o i t own aff rep here
  obtain ⟨changes,support,restricts⟩ := F.III11 P h b m i j own primary rj ri change idea edge
  exact ⟨i,seen,here,fun gain => gain.elim (Or.inl ∘ changes s t) (Or.inr ∘ support ∘ helps),
    fun loss => loss.elim (Or.inl ∘ changes t s) (Or.inr ∘ restricts ∘ hinders)⟩

theorem III12 (A : ThroughIIConstitution.AffectionLayer F.C)
    (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
    (h g b e : F.M.Thing) (o : F.M.Operation) (s t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (external : F.N.Body e)
    (aff : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (gain : P.bodyIncreases b s t ∨ F.affect.supportsExercise e b) :
    R.tendsTowardImage h e t := by
  obtain ⟨i,seen,here,helps,_⟩ :=
    F.comparisonOfSameImage A P R h g b e o s t human finite hg own external aff unblocked
  exact R.favorablePresentationExercisesEffort h e i s t (F.persistence.III06 h finite) seen here (helps gain)

theorem III13 (A : ThroughIIConstitution.AffectionLayer F.C)
    (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
    (h g b e : F.M.Thing) (o : F.M.Operation) (s t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (external : F.N.Body e)
    (aff : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (loss : P.bodyIncreases b t s ∨ F.affect.impedesExercise e b) :
    ∃ d, R.contraryPresentation d e ∧ R.seeksCounterimage h d t ∧
       (ImaginesAt A.humanBody A.imagination h d t → A.imagination.blocksPresence h e t) := by
  obtain ⟨i,seen,here,_,loses⟩ :=
    F.comparisonOfSameImage A P R h g b e o s t human finite hg own external aff unblocked
  have mental := loses loss
  obtain ⟨d,contrary⟩ := R.harmfulPresentationAdmitsCounterimage h e i s t seen here mental
  have blocker := R.counterimageWouldBlockPresentation h d e t contrary
  exact ⟨d,contrary,R.harmfulPresentationExercisesEffort h d e i s t
    (F.persistence.III06 h finite) seen here mental contrary blocker,blocker⟩

theorem III13c (A : ThroughIIConstitution.AffectionLayer F.C)
    (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
    (h g b e : F.M.Thing) (o : F.M.Operation) (s t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (external : F.N.Body e)
    (aff : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (loss : P.bodyIncreases b t s ∨ F.affect.impedesExercise e b) :
    R.avoidsImage h e t := by
  obtain ⟨d,contrary,effort,_⟩ := F.III13 A P R h g b e o s t human finite hg own external aff unblocked loss
  exact R.seekingExclusionCountsAsAvoidance h d e t contrary effort

/-- Historical bodily involvement does not establish today's
activation. This law says that the same idea carries a reactivated
bodily occurrence, not that the external object is present today. -/
structure CurrentImageReactivation (A : ThroughIIConstitution.AffectionLayer F.C) : Prop where
  currentOccurrenceFromPresentHistory :
    ∀ h b e i s o t, A.imagination.affectAt b e o s →
      F.N.occurrenceRepresentedBy i b o → F.N.perceivesOccurrenceIdea h i →
      A.imagination.presentsAsHere h e i t →
      ∃ q, A.imagination.affectAt b e q t ∧ F.N.occurrenceRepresentedBy i b q

theorem III12FromImagining (A : ThroughIIConstitution.AffectionLayer F.C)
    (D : ThroughIIConstitution.DatedPresentationLaws F.C A)
    (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
    (J : CurrentImageReactivation F A) (h g b e : F.M.Thing) (i : F.M.Idea) (s t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (different : e ≠ b)
    (seen : F.N.perceivesOccurrenceIdea h i) (here : A.imagination.presentsAsHere h e i t)
    (gain : P.bodyIncreases b s t ∨ F.affect.supportsExercise e b) : R.tendsTowardImage h e t := by
  obtain ⟨d,ownD,history⟩ := F.C.II26 A D h g human finite.1 hg
  obtain ⟨u,j,_,_,primary,tag,_,only,_⟩ := F.C.II13 h g human finite.1 hg
  have same := (only d ownD).trans (only b own).symm
  subst d
  have tagB : F.M.ideatum j = .existence b := (only b own).symm ▸ tag
  obtain ⟨past,o,_,_,aff,rep⟩ := history e i t different seen
    (D.presentationMakesActualClaim h e i t seen here)
  obtain ⟨q,now,points⟩ := J.currentOccurrenceFromPresentHistory h b e i past o t aff rep seen here
  obtain ⟨m,ri,cause,modification,idea,supports,_⟩ :=
    R.imageStaysWithSameModification h b e q i t own now points here
  obtain ⟨comparison,helps,_⟩ := F.III11 P h b m i j own primary tagB ri modification idea cause
  have mental : F.MentalGain P h i s t :=
    gain.elim (Or.inl ∘ comparison s t) (Or.inr ∘ helps ∘ supports)
  exact R.favorablePresentationExercisesEffort h e i s t (F.persistence.III06 h finite) seen here mental

end ThroughIIIEmbodied
end EthicaClosed

#print axioms EthicaClosed.ThroughIIIEmbodied.III09
#print axioms EthicaClosed.ThroughIIIEmbodied.III10
#print axioms EthicaClosed.ThroughIIIEmbodied.III11
#print axioms EthicaClosed.ThroughIIIEmbodied.III12
#print axioms EthicaClosed.ThroughIIIEmbodied.III13
#print axioms EthicaClosed.ThroughIIIEmbodied.III13c
#print axioms EthicaClosed.ThroughIIIEmbodied.III12FromImagining
