import Ethica.Closed.FreedomWithOthers
import Ethica.Closed.ParallelRepresentation

namespace EthicaClosed.ThroughII
open EthicaPartI EthicaPartII EthicaPartIII
variable (F : ThroughII)

structure LocalAffectParallelism where
  belongsToBody : F.I.val.val.Thing → F.I.val.val.Thing → Prop
  contemplatedBy : F.I.val.val.Thing → F.I.val.val.Idea → Prop
  bodilyOrderHere : F.I.val.val.Thing → F.I.val.val.Thing → F.I.val.val.Thing → Prop
  thoughtOrderHere : F.I.val.val.Thing → F.I.val.val.Idea → F.I.val.val.Idea → Prop
  scopedBodyChainIsTaggedCausalOrder :
    ∀ b x y, belongsToBody b x → belongsToBody b y →
      (bodilyOrderHere b x y ↔ F.I.val.val.causes x (.existence y))
  scopedThoughtChainIsThisIdeaOrder :
    ∀ h i j, contemplatedBy h i → contemplatedBy h j →
      (thoughtOrderHere h i j ↔ F.II.val.val.ideaConnection i j)

/-- Compare exactly two tagged chains only on their registered
body and contemplated-idea interfaces. No cross-attribute influence
or creation of a perception follows from this equivalence. -/
theorem V01ScopedOrderTransport (L : LocalAffectParallelism F)
    (h b x y : F.I.val.val.Thing) (i j : F.I.val.val.Idea)
    (whereX : L.belongsToBody b x) (whereY : L.belongsToBody b y)
    (inMindI : L.contemplatedBy h i) (inMindJ : L.contemplatedBy h j)
    (ri : F.I.val.val.ideatum i = .existence x) (rj : F.I.val.val.ideatum j = .existence y) :
    L.thoughtOrderHere h i j ↔ L.bodilyOrderHere b x y := by
  have order := EthicaPartII.Extended.II07Tagged F.I F.II x (.existence y) i j ri rj
  exact (L.scopedThoughtChainIsThisIdeaOrder h i j inMindI inMindJ).trans
    (order.symm.trans (L.scopedBodyChainIsTaggedCausalOrder b x y whereX whereY).symm)

theorem V01 (L : LocalAffectParallelism F) (R : AttrDeterminationBridges F.N)
    (h b x y : F.I.val.val.Thing) (i j : F.I.val.val.Idea) (o : F.I.val.val.Operation)
    (own : F.N.directMindObject h b)
    (whereX : L.belongsToBody b x) (whereY : L.belongsToBody b y)
    (inMindI : L.contemplatedBy h i) (inMindJ : L.contemplatedBy h j)
    (ri : F.I.val.val.ideatum i = .existence x) (rj : F.I.val.val.ideatum j = .existence y)
    (body : F.N.Body b) (ab : F.I.val.val.Exists b) (ai : F.I.val.val.Exists (F.N.ideaMode i)) :
    F.N.directMindObject h b ∧ (L.thoughtOrderHere h i j ↔ L.bodilyOrderHere b x y) ∧
      ¬ R.bodyDeterminesThinking b i ∧ ¬ R.thinkingDeterminesBody i b o := by
  exact ⟨own,F.V01ScopedOrderTransport L h b x y i j whereX whereY inMindI inMindJ ri rj,
    F.III02 R b i o body ab ai⟩

end EthicaClosed.ThroughII

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)

def DirectedEpisode (h source e : F.M.Thing) (t : F.M.Time) (k : Direction) : Prop :=
  F.Felt A E D h e t k ∧ E.attributesExternally h source e t

structure AttributionDetachment where
  reconnectsWithOtherThought : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Time → Prop
  vacillationDueToThisDirectedEpisode : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  derivativeVacillationNeedsDirectedJoyOrSadness :
    ∀ h s e t, vacillationDueToThisDirectedEpisode h s e t →
      DirectedEpisode F A E D h s e t .joy ∨ DirectedEpisode F A E D h s e t .sadness

theorem V02 (J : AttributionDetachment F A E D)
    (h s e : F.M.Thing) (i : F.M.Idea) (before after : F.M.Time)
    (ordered : F.N.timeNoLater before after) (changed : before ≠ after)
    (formerly : E.attributesExternally h s e before)
    (detached : ¬ E.attributesExternally h s e after)
    (rejoined : J.reconnectsWithOtherThought h e i after) :
    F.N.timeNoLater before after ∧ before ≠ after ∧
      E.attributesExternally h s e before ∧ J.reconnectsWithOtherThought h e i after ∧
      ¬ DirectedEpisode F A E D h s e after .joy ∧
      ¬ DirectedEpisode F A E D h s e after .sadness ∧
      ¬ J.vacillationDueToThisDirectedEpisode h s e after := by
  have noLove : ¬ DirectedEpisode F A E D h s e after .joy := fun love => detached love.2
  have noHate : ¬ DirectedEpisode F A E D h s e after .sadness := fun hate => detached hate.2
  exact ⟨ordered,changed,formerly,rejoined,noLove,noHate,fun wave =>
    (J.derivativeVacillationNeedsDirectedJoyOrSadness h s e after wave).elim noLove noHate⟩

/-- An external attribution can remain a fact about the affect without
    being entertained in the current thought. This narrower reading
    tests detachment of the considered cause, not removal of history. -/
structure AttentionalDetachment where
  entertainsExternalAttribution : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  reconnectsWithOtherThought : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Time → Prop
  vacillatesThroughConsideredCause : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  consideredOriginHasAttribution :
    ∀ h s e t, entertainsExternalAttribution h s e t → E.attributesExternally h s e t
  thisVacillationRequiresConsideredCause :
    ∀ h s e t, vacillatesThroughConsideredCause h s e t → entertainsExternalAttribution h s e t

theorem V02ConsideredCause (J : AttentionalDetachment F A E)
    (h s e : F.M.Thing) (i : F.M.Idea) (before after : F.M.Time)
    (ordered : F.N.timeNoLater before after) (changed : before ≠ after)
    (formerly : J.entertainsExternalAttribution h s e before)
    (detached : ¬ J.entertainsExternalAttribution h s e after)
    (rejoined : J.reconnectsWithOtherThought h e i after) :
    F.N.timeNoLater before after ∧ before ≠ after ∧ E.attributesExternally h s e before ∧
      J.reconnectsWithOtherThought h e i after ∧
      ¬ (DirectedEpisode F A E D h s e after .joy ∧ J.entertainsExternalAttribution h s e after) ∧
      ¬ (DirectedEpisode F A E D h s e after .sadness ∧ J.entertainsExternalAttribution h s e after) ∧
      ¬ J.vacillatesThroughConsideredCause h s e after := by
  exact ⟨ordered,changed,J.consideredOriginHasAttribution h s e before formerly,rejoined,
    fun x => detached x.2,fun x => detached x.2,
    fun x => detached (J.thisVacillationRequiresConsideredCause h s e after x)⟩

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed.ThroughIIIAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIAgency)

structure AdequateAffectUnderstanding where
  confoundedConceptionOf : F.M.Thing → F.M.Thing → F.M.Idea → Prop
  distinctConceptionOfSameMentalAspect : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Idea → Prop
  convertsOperativeExplanation :
    ∀ h e i j, confoundedConceptionOf h e i → F.agency.causedThroughIdea h i e →
      distinctConceptionOfSameMentalAspect h e i j → F.N.AdequateIdea j →
      F.agency.causedThroughIdea h j e

theorem V03 (U : AdequateAffectUnderstanding F) (h e : F.M.Thing) (i j : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (confused : U.confoundedConceptionOf h e i) (original : F.agency.causedThroughIdea h i e)
    (sameAspect : U.distinctConceptionOfSameMentalAspect h e i j)
    (seen : F.N.perceivesOccurrenceIdea h j) (adequate : F.N.AdequateIdea j) :
    F.layer.affect.Acts h e ∧ ¬ F.layer.affect.Suffers h e := by
  have operative := U.convertsOperativeExplanation h e i j confused original sameAspect adequate
  have active := ((F.III01 h j human actual seen).2 e operative).1 adequate
  exact ⟨active, F.layer.affect.actionAndPassionCannotBeSameEffectInSameScope h e active⟩

structure ComparativeAffectUnderstanding where
  moreKnown : F.M.Thing → F.M.Thing → F.M.Time → F.M.Time → Prop
  moreGoverned : F.M.Thing → F.M.Thing → F.M.Time → F.M.Time → Prop
  lessPassive : F.M.Thing → F.M.Thing → F.M.Time → F.M.Time → Prop
  comparesAtSameAspect : F.M.Thing → F.M.Thing → F.M.Time → F.M.Time → Prop
  greaterKnowledgeYieldsGreaterGovernment :
    ∀ h e s t, comparesAtSameAspect h e s t → moreKnown h e s t → moreGoverned h e s t
  greaterGovernmentYieldsLessPassivity :
    ∀ h e s t, comparesAtSameAspect h e s t → moreGoverned h e s t → lessPassive h e s t

theorem V03c (D : ComparativeAffectUnderstanding F) (h e : F.M.Thing) (s t : F.M.Time)
    (same : D.comparesAtSameAspect h e s t) (knows : D.moreKnown h e s t) :
    D.moreGoverned h e s t ∧ D.lessPassive h e s t :=
  let control := D.greaterKnowledgeYieldsGreaterGovernment h e s t same knows
  ⟨control,D.greaterGovernmentYieldsLessPassivity h e s t same control⟩

end EthicaClosed.ThroughIIIAgency

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII EthicaPartIII
variable (F : ThroughIIConstitution) (A : AffectionLayer F) (K : CommonKnowledgeLayer F A)

structure CommonAspectOfModification where
  conceptOfThatModificationThrough : F.M.Idea → F.M.Thing → F.M.Operation → F.M.Thing → Prop
  exposesUniversalAspect :
    ∀ h b o i a, F.N.Body b → F.N.directMindObject h b → F.N.occurrenceRepresentedBy i b o →
      F.N.perceivesOccurrenceIdea h i → CommonInFamily F.N K.common F.N.Body a →
      ∃ q, conceptOfThatModificationThrough q b o a ∧
        K.asCommon h a q ∧ F.N.perceivesOccurrenceIdea h q

theorem V04 (D : CommonAspectOfModification F A K)
    (L : InitialPhysicsLaws A.motion) (P : BodyMotionBridges A.motion)
    (g h b : F.M.Thing) (j : F.M.Idea) (o : F.M.Operation)
    (hg : F.M.God g) (human : F.N.human h) (actual : F.M.Exists h)
    (body : F.N.Body b) (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence b) (finite : F.M.FiniteDeterminate b)
    (occurs : F.N.objectOccurrence b o) :
    ∃ a q, CommonInFamily F.N K.common F.N.Body a ∧ D.conceptOfThatModificationThrough q b o a ∧
      F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q := by
  obtain ⟨i,rep,_,_,_,seen⟩ := F.II12ForPrimary h g b human actual hg j primary tag finite o occurs
  obtain ⟨a,common,no⟩ := F.II38 A K L P g hg
  obtain ⟨q,ofThis,asCommon,access⟩ := D.exposesUniversalAspect h b o i a body own rep seen common
  exact ⟨a,q,common,ofThis,access,(no h human actual).2 q asCommon access⟩

/-- V.4, at a selected bodily operation instead of a claim that
    every modification can already be projected to some concept.
    The feature must contribute to this operation, not merely belong
    to the body in isolation. The resulting adequacy is of q. -/
theorem V04AtRecognizedChange (g h b e a : F.M.Thing) (o : F.M.Operation)
    (hg : F.M.God g) (human : F.N.human h) (actual : F.M.Exists h)
    (own : F.N.directMindObject h b) (internal : F.N.Body b) (outside : F.N.Body e)
    (shared : CommonInFamily F.N K.common F.N.Body a)
    (joint : A.motion.jointlyDeterminesEffect b e o)
    (through : K.recognition.actsThroughFeature b e o a) :
    ∃ i q, F.N.occurrenceRepresentedBy i b o ∧ F.N.perceivesOccurrenceIdea h i ∧
      K.recognition.isIdeaOfFeature q a ∧ F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q :=
  F.commonNotionAtAffection A K F.N.Body a h g b e o human actual hg own outside
    shared internal outside joint through

structure ReflectingOnAnAffect (D : CommonAspectOfModification F A K)
    (S : EthicaPartIII.Vocabulary F.N) where
  conceptContainedInAffect : F.M.Idea → F.M.Idea → Prop
  sameChangeCarriesTheAspect :
    ∀ b e i q o a, S.ideaOfModification i e → F.N.occurrenceRepresentedBy i b o →
      D.conceptOfThatModificationThrough q b o a → conceptContainedInAffect i q

theorem V04c (D : CommonAspectOfModification F A K) (S : EthicaPartIII.Vocabulary F.N)
    (R : ReflectingOnAnAffect F A K D S)
    (L : InitialPhysicsLaws A.motion) (P : BodyMotionBridges A.motion)
    (g h b e : F.M.Thing) (j i : F.M.Idea) (o : F.M.Operation) (t u : F.M.Time)
    (hg : F.M.God g) (human : F.N.human h) (actual : F.M.Exists h)
    (body : F.N.Body b) (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence b) (finite : F.M.FiniteDeterminate b)
    (occurs : F.N.objectOccurrence b o)
    (affect : S.Affect b e i t u) (same : F.N.occurrenceRepresentedBy i b o) :
    ∃ a q, CommonInFamily F.N K.common F.N.Body a ∧ D.conceptOfThatModificationThrough q b o a ∧
      R.conceptContainedInAffect i q ∧ F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q := by
  obtain ⟨a,q,common,thisChange,seen,adequate⟩ :=
    F.V04 A K D L P g h b j o hg human actual body own primary tag finite occurs
  exact ⟨a,q,common,thisChange,R.sameChangeCarriesTheAspect b e i q o a affect.2.2 same thisChange,seen,adequate⟩

end EthicaClosed.ThroughIIConstitution
