import Ethica.Closed.ImitatedAffects
import Ethica.PartIII.Conduct

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
variable (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
variable (V : ImaginedFates F A E D P R) (U : SocialImageTransfer F A E D P R V)
variable (K : ImitationConditions F A E D P R V U)

section EarlierPresentation

variable (P' : QualitativeParallelPower F) (R' : PresentedImageEffort F A P')
    (V' : PresentedFateLaws F A E D P' R')

/-- The image and practical aim retain the same result, but an
aim does not assert the result is realized externally. -/
structure PresentedPracticalAim where
  aimsToProduce : F.M.Thing → F.M.Thing → F.M.Time → Prop
  sameResultAvailable : F.M.Thing → F.M.Thing → F.M.Time → Prop
  tendingTowardsAvailableResultSuppliesAim :
    ∀ h e t, R'.tendsTowardImage h e t → sameResultAvailable h e t → aimsToProduce h e t

include V' in
theorem III28PresentedPromote (Q' : PresentedPracticalAim F A P' R')
    (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (joyFrom : F.AffectiveOrientation A E D h e t .joy) (available : Q'.sameResultAvailable h e t) :
    Q'.aimsToProduce h e t :=
  Q'.tendingTowardsAvailableResultSuppliesAim h e t
    (F.lovedPresentedImageEffort A E D P' R' V' h g b e o t human finite hg own body affects unblocked joyFrom)
    available
/-- The imagined outcome must be a meaningful way to remove the
very target disliked. Its being imagined or pleasant is not enough. -/
structure PresentedRemovalMeaning (Q' : PresentedPracticalAim F A P' R') where
  removalOutcome : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  aimsToRemove : F.M.Thing → F.M.Thing → F.M.Time → Prop
  removalMeansTargetsSameObject :
    ∀ h z e t, removalOutcome h z e t → Q'.aimsToProduce h z t → aimsToRemove h e t

include V' in
theorem III28PresentedRemove (Q' : PresentedPracticalAim F A P' R')
    (S : PresentedRemovalMeaning F A P' R' Q')
    (h g b e x z : F.M.Thing) (o oz : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e) (outcomeBody : F.N.Body z)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (outcomeAffects : A.imagination.affectAt b z oz t) (outcomeOpen : ¬ A.imagination.blocksPresence h z t)
    (hate : F.AffectiveOrientation A E D h e t .sadness) (loss : V'.destroyedImage .exclude h e x t)
    (source : E.attributesExternally h z x t) (available : Q'.sameResultAvailable h z t)
    (outcome : S.removalOutcome h z e t) :
    S.aimsToRemove h e t := by
  have joy := F.III20Presented A E D P' R' V' h g b e x o t human finite hg own body affects unblocked hate loss
  have aim := F.III28PresentedPromote A E D P' R' V' Q' h g b z oz t
    human finite hg own outcomeBody outcomeAffects outcomeOpen ⟨x,joy,source⟩ available
  exact S.removalMeansTargetsSameObject h z e t outcome aim

end EarlierPresentation

structure PracticalIntent where
  aimsToProduce : F.M.Thing → F.M.Thing → F.M.Time → Prop
  aimsToRemove : F.M.Thing → F.M.Thing → F.M.Time → Prop
  removalOutcome : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b28PresentationEffortAimsAtProduction :
    ∀ h e t, R.tendsTowardImage h e t → aimsToProduce h e t
  b28OutcomeOfRemovalTargetsSameObject :
    ∀ h z e t, removalOutcome h z e t → aimsToProduce h z t → aimsToRemove h e t

variable (Q : PracticalIntent F A P R)

include V in
theorem III28Promote (h g b e x : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (joy : F.Felt A E D h x t .joy) (source : E.attributesExternally h e x t) :
    Q.aimsToProduce h e t := by
  exact Q.b28PresentationEffortAimsAtProduction h e t
    (F.lovedImageEffort A E D P R V h g b e o t human finite hg own body affects unblocked ⟨x,joy,source⟩)

theorem III28Remove (h g b e x z : F.M.Thing) (o oz : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e) (outcomeBody : F.N.Body z)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (outcomeAffects : A.imagination.affectAt b z oz t) (outcomeOpen : ¬ A.imagination.blocksPresence h z t)
    (hate : F.AffectiveOrientation A E D h e t .sadness) (loss : V.destroyedImage .exclude h e x t)
    (source : E.attributesExternally h z x t) (outcome : Q.removalOutcome h z e t) :
    Q.aimsToRemove h e t := by
  have joy := F.III20 A E D P R V h g b e x o t human finite hg own body affects unblocked hate loss
  have aim := F.III28Promote A E D P R V Q h g b z x oz t human finite hg own
    outcomeBody outcomeAffects outcomeOpen joy source
  exact Q.b28OutcomeOfRemovalTargetsSameObject h z e t outcome aim

structure SocialConduct (Q : PracticalIntent F A P R) where
  depictsReview : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Thing → F.M.Time → Prop
  actImage : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  undertakes : F.M.Thing → F.M.Thing → F.M.Time → Prop
  withholds : F.M.Thing → F.M.Thing → F.M.Time → Prop
  b29ReviewAttributesResponseToReviewedAct :
    ∀ h b i e x act t k, depictsReview h i e act t → K.responseOfSameKind b i x k →
      E.attributesExternally h act x t
  b29CarrierTransfersAssessment :
    ∀ h v act x t, actImage h v act t → E.attributesExternally h act x t →
      E.attributesExternally h v x t
  b29CarrierAimIsPracticalAimForAct :
    ∀ h v act t, actImage h v act t → Q.aimsToProduce h v t → undertakes h act t
  b29DisapprovalMovesToWithholding :
    ∀ h act x t, F.Felt A E D h x t .sadness → E.attributesExternally h act x t → withholds h act t

variable (L : SocialConduct F A E D P R V U K Q)

theorem III29 (h g b e y act v : F.M.Thing) (o oa : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e) (carrierBody : F.N.Body v)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (carrierAffects : A.imagination.affectAt b v oa t) (carrierOpen : ¬ A.imagination.blocksPresence h v t)
    (carrier : L.actImage h v act t)
    (similar : K.similarBodies b e) (neutral : K.neutralToward h e t)
    (review : ∀ i, F.N.occurrenceRepresentedBy i b o →
      A.imagination.presentsAsHere h e i t → L.depictsReview h i e act t) :
    ((∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
       K.depictsAffect h i e y t .joy) → L.undertakes h act t) ∧
    ((∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
       K.depictsAffect h i e y t .sadness) → L.withholds h act t) := by
  constructor
  · intro depicted
    obtain ⟨i,x,rep,here,same,felt⟩ :=
      F.III27 A E D P R V U K h g b e y o t .joy human finite.1 hg own body affects unblocked similar neutral depicted
    have src := L.b29ReviewAttributesResponseToReviewedAct h b i e x act t .joy (review i rep here) same
    have prior := F.III28Promote A E D P R V Q h g b v x oa t human finite hg own carrierBody carrierAffects carrierOpen
      felt (L.b29CarrierTransfersAssessment h v act x t carrier src)
    exact L.b29CarrierAimIsPracticalAimForAct h v act t carrier prior
  · intro depicted
    obtain ⟨i,x,rep,here,same,felt⟩ :=
      F.III27 A E D P R V U K h g b e y o t .sadness human finite.1 hg own body affects unblocked similar neutral depicted
    exact L.b29DisapprovalMovesToWithholding h act x t felt
      (L.b29ReviewAttributesResponseToReviewedAct h b i e x act t .sadness (review i rep here) same)

structure SelfAssessment (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge) where
  performedIn : F.M.Thing → F.M.Thing → F.M.Operation → F.M.Time → Prop
  depictsEffectOfOwnAct : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Thing → F.M.Time → Prop
  seesSelfAsCause : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b30MediatedAwarenessAndAttribution :
    ∀ h e b i x act o t k, S.knowsSelf h → performedIn h act o t →
      F.N.occurrenceRepresentedBy i b o → depictsEffectOfOwnAct h i e act t →
      K.responseOfSameKind b i x k → seesSelfAsCause h act x t

theorem III30 (M : ThroughIIConstitution.ReflectionLayer F.C)
    (B : MetaperceptionBridges F.N M.links)
    (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
    (J : SelfAssessment F A E D P R V U K S)
    (h g b e y act : F.M.Thing) (o : F.M.Operation) (t : F.M.Time) (k : ImitatedKind)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : K.similarBodies b e) (neutral : K.neutralToward h e t)
    (depictsAffect : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      K.depictsAffect h i e y t k)
    (depictsAct : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      J.depictsEffectOfOwnAct h i e act t)
    (performed : J.performedIn h act o t) :
    ∃ i x, F.N.occurrenceRepresentedBy i b o ∧ F.ImitatedFeeling A E D h x t k ∧ J.seesSelfAsCause h act x t := by
  obtain ⟨i,x,rep,here,same,felt⟩ :=
    F.III27 A E D P R V U K h g b e y o t k human actual hg own body affects unblocked similar neutral depictsAffect
  obtain ⟨b₀,declared,_,_,through⟩ := F.C.II23 A M B S h g human actual hg
  obtain ⟨w,_,bodyW,_,_,_,_,only,_⟩ := F.C.II13 h g human actual hg
  have eq := (only b₀ declared).trans (only b own).symm
  subst b₀
  have bodyB : F.N.Body b := (only b own).symm ▸ bodyW
  have joint := A.replay.b17OccurringAffectionUsesJointNature b e o t affects
  have occ := A.content.b16AffectionMakesBodilyOccurrence b e o bodyB body joint
  exact ⟨i,x,rep,felt,J.b30MediatedAwarenessAndAttribution h e b i x act o t k
    (through e o joint occ) performed rep (depictsAct i rep here) same⟩

section PresentedReview

variable (P' : QualitativeParallelPower F) (R' : PresentedImageEffort F A P')
    (V' : PresentedFateLaws F A E D P' R')
variable (J : EarlierScopedImitation F A E D)

/-- An act is a practical object; the bodily carrier of its image
is not identified with the act that this image is about. -/
structure PresentedActionReview (Q' : PresentedPracticalAim F A P' R') where
  reviews : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Thing → F.M.Time → Prop
  presentsAct : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  aimsAtAct : F.M.Thing → F.M.Thing → F.M.Time → Prop
  sameReviewAndCarrierAim : ∀ h e i a v t, reviews h i e a t → presentsAct h v a t →
    Q'.aimsToProduce h v t → aimsAtAct h a t

include V' in
theorem III29FromEarlierJoy (Q' : PresentedPracticalAim F A P' R')
    (L' : PresentedActionReview F A P' R' Q')
    (h g b e y a v : F.M.Thing) (o ov : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e) (carrierBody : F.N.Body v)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (carrierAffects : A.imagination.affectAt b v ov t) (carrierOpen : ¬ A.imagination.blocksPresence h v t)
    (carrier : L'.presentsAct h v a t) (available : Q'.sameResultAvailable h v t)
    (similar : J.similarInThisOperation b e o) (neutral : F.NoEarlierLoveOrHate A E D h e t)
    (neutralCarrier : F.NoEarlierLoveOrHate A E D h v t)
    (represented : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      J.depictsAffect h i e y t .joy ∧ J.depictsCause h i e v t ∧ L'.reviews h i e a t) :
    L'.aimsAtAct h a t := by
  obtain ⟨i,x,rep,here,same,felt⟩ := F.III27AtEarlierNeutrality A E D J h g b e y o t .joy human finite.1
    hg own body affects unblocked similar neutral (fun i rp hi => (represented i rp hi).1)
  obtain ⟨depicted,cause,review⟩ := represented i rep here
  have joyFrom := F.imitatedJoyAttributedOnSameImage A E D J h b e y x v o i t neutralCarrier cause depicted same felt
  exact L'.sameReviewAndCarrierAim h e i a v t review carrier
    (F.III28PresentedPromote A E D P' R' V' Q' h g b v ov t human finite hg own carrierBody
      carrierAffects carrierOpen joyFrom available)

end PresentedReview

section EarlierSelfAssessment

variable (J : EarlierScopedImitation F A E D)

/-- The prior deed is an input, not a consequence of social approval.
Linking the copied affect to one's own deed is also a separate condition. -/
structure AssessmentOfPriorDeed (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge) where
  performedIn : F.M.Thing → F.M.Thing → F.M.Operation → F.M.Time → Prop
  depictsEffectOfOwnAct : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Thing → F.M.Time → Prop
  seesSelfAsCause : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  sameDeedIdentifiesCause :
    ∀ h e b i x act o t k, S.knowsSelf h → performedIn h act o t →
      F.N.occurrenceRepresentedBy i b o → depictsEffectOfOwnAct h i e act t →
      J.responseOfSameKind b o i x k → seesSelfAsCause h act x t

theorem selfKnowledgeThroughThisBodilyOccurrence (M : ThroughIIConstitution.ReflectionLayer F.C)
    (B : MetaperceptionBridges F.N M.links)
    (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
    (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e) (affects : A.imagination.affectAt b e o t) :
    S.knowsSelf h := by
  obtain ⟨b₀,declared,_,_,through⟩ := F.C.II23 A M B S h g human actual hg
  obtain ⟨w,_,bodyW,_,_,_,_,only,_⟩ := F.C.II13 h g human actual hg
  have eq := (only b₀ declared).trans (only b own).symm
  subst b₀
  have bodyB : F.N.Body b := (only b own).symm ▸ bodyW
  have joint := A.replay.b17OccurringAffectionUsesJointNature b e o t affects
  exact through e o joint (A.content.b16AffectionMakesBodilyOccurrence b e o bodyB body joint)

theorem III30AtEarlierNeutrality (M : ThroughIIConstitution.ReflectionLayer F.C)
    (B : MetaperceptionBridges F.N M.links)
    (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
    (L' : AssessmentOfPriorDeed F A E D J S)
    (h g b e y a : F.M.Thing) (o : F.M.Operation) (t : F.M.Time) (k : ImitatedKind)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : J.similarInThisOperation b e o) (neutral : F.NoEarlierLoveOrHate A E D h e t)
    (represented : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      J.depictsAffect h i e y t k ∧ L'.depictsEffectOfOwnAct h i e a t)
    (performed : L'.performedIn h a o t) :
    ∃ i x, F.N.occurrenceRepresentedBy i b o ∧ F.ImitatedFeeling A E D h x t k ∧ L'.seesSelfAsCause h a x t := by
  obtain ⟨i,x,rep,here,same,felt⟩ := F.III27AtEarlierNeutrality A E D J h g b e y o t k human actual
    hg own body affects unblocked similar neutral (fun i rp hi => (represented i rp hi).1)
  have knows := F.selfKnowledgeThroughThisBodilyOccurrence A M B S h g b e o t human actual hg own body affects
  exact ⟨i,x,rep,felt,L'.sameDeedIdentifiesCause h e b i x a o t k
    knows performed rep (represented i rep here).2 same⟩

end EarlierSelfAssessment

end EthicaClosed.ThroughIIIEmbodied
#print axioms EthicaClosed.ThroughIIIEmbodied.III28Promote
#print axioms EthicaClosed.ThroughIIIEmbodied.III28Remove
#print axioms EthicaClosed.ThroughIIIEmbodied.III29
#print axioms EthicaClosed.ThroughIIIEmbodied.III30

#print axioms EthicaClosed.ThroughIIIEmbodied.III28PresentedRemove
