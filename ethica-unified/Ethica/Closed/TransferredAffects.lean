import Ethica.Closed.GratitudeAndConflict

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII

section PresentedHostility
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
variable (P : QualitativeParallelPower F) (R : PresentedImageEffort F A P)
variable (V : PresentedFateLaws F A E D P R)
variable (U : PresentedSocialImageTransfer F A E D P R V)

/-- The observer transfers sadness from this observed episode only
when the depicted hostility names this rival in the same episode.
No universally quantified link to every response is needed. -/
theorem III45Presented
    (h g b beloved rival x : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b beloved t)
    (love : F.AffectiveOrientation A E D h beloved t .joy)
    (observedSadness : U.depictsSadness .protect h beloved x t)
    (rivalInThatDepiction : U.depictsThroughCause h beloved x rival t) :
    F.AffectiveOrientation A E D h rival t .sadness :=
  (F.III22Presented A E D P R V U h g b beloved x rival episode.operation t
    human finite hg own episode.body episode.occurs episode.openImage love rivalInThatDepiction).2 observedSadness

end PresentedHostility


/-- This is the positive analogue of III.38, with no assumption
that the two effects combine by numerical addition. -/
theorem III44 {L W B Z H : Type} [LT L] [LT W] [LT B] [LT H]
    (D : ReversalComparison L W B Z H) (z : Z) (pastHate : L)
    (comparedToNoHate : D.noPrior < pastHate) :
    D.outcome z D.noPrior < D.outcome z pastHate :=
  III38AboveBaseline D z pastHate comparedToNoHate

variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
variable (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
variable (V : ImaginedFates F A E D P R) (U : SocialImageTransfer F A E D P R V)
variable (K : ImitationConditions F A E D P R V U)

/-- A genuinely replaced stance is described by separate times and
a fresh joy attributed to the same object, not by comparison alone. -/
theorem III44SameObject (h e fresh : F.M.Thing) (before after : F.M.Time)
    (ordered : F.N.timeNoLater before after) (later : before ≠ after)
    (old : F.AffectiveOrientation A E D h e before .sadness)
    (ceased : ¬ F.AffectiveOrientation A E D h e after .sadness)
    (freshJoy : F.Felt A E D h fresh after .joy) (source : E.attributesExternally h e fresh after) :
    F.AffectiveOrientation A E D h e before .sadness ∧
    ¬ F.AffectiveOrientation A E D h e after .sadness ∧
    F.AffectiveOrientation A E D h e after .joy ∧ F.N.timeNoLater before after ∧ before ≠ after :=
  ⟨old,ceased,⟨fresh,freshJoy,source⟩,ordered,later⟩

structure CrossPerspective where
  depictsReciprocatedHatred : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b45RespondedHatredBecomesObservedSadness :
    ∀ observer beloved rival x t, depictsReciprocatedHatred observer beloved rival t →
      U.depictsSadness .protect observer beloved x t
  b45ObservedHostilitySuppliesSameCause :
    ∀ observer beloved rival x t, depictsReciprocatedHatred observer beloved rival t →
      U.depictsSadness .protect observer beloved x t → U.depictsThroughCause observer beloved x rival t

/-- The two perspectives have separate body/occurrence witnesses.
Nothing here infers that the observed return of hatred is real. -/
theorem III45 (S : CrossPerspective F A E D P R V U)
    (h g b e rival x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (love : F.AffectiveOrientation A E D h e t .joy)
    (reciprocatedInDepictedEpisode : S.depictsReciprocatedHatred h e rival t) :
    F.AffectiveOrientation A E D h rival t .sadness := by
  have sadness := S.b45RespondedHatredBecomesObservedSadness h e rival x t reciprocatedInDepictedEpisode
  have cause := S.b45ObservedHostilitySuppliesSameCause h e rival x t reciprocatedInDepictedEpisode sadness
  exact (F.III22 A E D P R V U h g b e x rival o t human finite hg own body affects unblocked love cause).2 sadness

structure UniversalLabeling where
  representedAsMember : F.M.Thing → F.M.Thing → Prop
  b46LabelIsCue :
    ∀ e f, representedAsMember e f → E.cue e f

theorem III46 (B : UniversalLabeling F A E) (h e f y : F.M.Thing)
    (t : F.M.Time) (k : Direction)
    (origin : B.representedAsMember e f) (originFelt : F.Felt A E D h y t k)
    (association : D.elicited h e y t) (labelNotEfficient : ¬ E.efficientSource f y) :
    F.AffectiveOrientation A E D h e t k ∧
      ∀ z, B.representedAsMember z f → ImaginesAt A.humanBody A.imagination h z t →
        F.AffectiveOrientation A E D h z t k := by
  refine ⟨F.III15c A E D h e y t k originFelt association,?_⟩
  intro z member image
  exact (F.III16 A E D h e z f y t k association (B.b46LabelIsCue e f origin)
    (B.b46LabelIsCue z f member) image originFelt.2 labelNotEfficient).1

/-- Joy at imagined loss and shared sadness need not be the same
reaction. The condition of neutral imitation remains explicit. -/
theorem III47 (h g b e x y : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : K.similarBodies b e) (neutralInThisScope : K.neutralToward h e t)
    (depicts : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      K.depictsAffect h i e y t .sadness)
    (joyAtLoss : F.Felt A E D h x t .joy) :
    ∃ z, x ≠ z ∧ F.Felt A E D h x t .joy ∧ F.Felt A E D h z t .sadness := by
  obtain ⟨_,z,_,_,_,sad⟩ :=
    F.III27 A E D P R V U K h g b e y o t .sadness human actual hg own body affects unblocked similar neutralInThisScope depicts
  refine ⟨z,?_,joyAtLoss,sad⟩
  intro same
  exact Direction.noConfusion (joyAtLoss.2.symm.trans (same.symm ▸ sad.2))


section ScopedCompassion
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
variable (J : EarlierScopedImitation F A E D)

/-- Earlier neutrality is indexed to the person now imagined, not
to the prior loss. The resulting grief and the independently given
joy cannot be the same affection at this date. -/
theorem III47AtEarlierNeutrality
    (h g b e y x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : J.similarInThisOperation b e o) (neutral : F.NoEarlierLoveOrHate A E D h e t)
    (depicts : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      J.depictsAffect h i e y t .sadness)
    (priorJoy : F.Felt A E D h x t .joy) :
    ∃ z, x ≠ z ∧ F.Felt A E D h x t .joy ∧ F.Felt A E D h z t .sadness := by
  obtain ⟨_,z,_,_,_,sad⟩ :=
    F.III27AtEarlierNeutrality A E D J h g b e y o t .sadness
      human actual hg own body affects unblocked similar neutral depicts
  refine ⟨z,?_,priorJoy,sad⟩
  intro same
  exact Direction.noConfusion (priorJoy.2.symm.trans (same.symm ▸ sad.2))

end ScopedCompassion

end EthicaClosed.ThroughIIIEmbodied
#print axioms EthicaClosed.ThroughIIIEmbodied.III44
#print axioms EthicaClosed.ThroughIIIEmbodied.III44SameObject
#print axioms EthicaClosed.ThroughIIIEmbodied.III45
#print axioms EthicaClosed.ThroughIIIEmbodied.III46
#print axioms EthicaClosed.ThroughIIIEmbodied.III47

#print axioms EthicaClosed.ThroughIIIEmbodied.III45Presented

#print axioms EthicaClosed.ThroughIIIEmbodied.III47AtEarlierNeutrality
