import Ethica.Closed.PracticalImages
import Ethica.PartIII.Reciprocity

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
variable (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
variable (V : ImaginedFates F A E D P R) (U : SocialImageTransfer F A E D P R V)
variable (K : ImitationConditions F A E D P R V U)
variable (Q : PracticalIntent F A P R)

def Stance.toKind : EthicaPartIII.Stance → ImitatedKind
  | .loves => .joy
  | .hates => .sadness
  | .wants => .desire

def Holds (h z : F.M.Thing) (t : F.M.Time) : EthicaPartIII.Stance → Prop
  | .loves => F.AffectiveOrientation A E D h z t .joy
  | .hates => F.AffectiveOrientation A E D h z t .sadness
  | .wants => E.Desire h z t

structure ReciprocalImages where
  directsTowards : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Thing → F.M.Time →
    EthicaPartIII.Stance → Prop
  contributionSupport : F.M.Thing → F.M.Thing → EthicaPartIII.Stance → F.M.Case → Prop
  freshSupport : F.M.Thing → F.M.Thing → F.M.Thing → EthicaPartIII.Stance → F.M.Case → Prop
  b31JoyKeepsItsObject :
    ∀ h b i e z x t, directsTowards h i e z t .loves →
      K.responseOfSameKind b i x .joy → U.depictsThroughCause h e x z t
  b31SadnessKeepsItsObject :
    ∀ h b i e z x t, directsTowards h i e z t .hates →
      K.responseOfSameKind b i x .sadness → U.depictsThroughCause h e x z t
  b31DesireKeepsItsObject :
    ∀ h b i e z x t, directsTowards h i e z t .wants →
      K.responseOfSameKind b i x .desire → E.Desire h x t → E.Desire h z t
  b31ImitationSuppliesSupport :
    ∀ h b i e z x t s, directsTowards h i e z t s →
      K.responseOfSameKind b i x (Stance.toKind s) → F.Holds A E D h z t s →
      freshSupport h e z s F.M.actualCase

variable (C : ReciprocalImages F A E D P R V U K)

theorem copiedStanceOnExactObject (h b e z x : F.M.Thing) (i : F.M.Idea) (t : F.M.Time)
    (s : EthicaPartIII.Stance) (directs : C.directsTowards h i e z t s)
    (same : K.responseOfSameKind b i x (Stance.toKind s))
    (felt : F.ImitatedFeeling A E D h x t (Stance.toKind s)) :
    F.Holds A E D h z t s := by
  cases s with
  | loves =>
    exact F.socialExternalAttribution A E D P R V U h e x z t .joy (C.b31JoyKeepsItsObject h b i e z x t directs same) felt
  | hates =>
    exact F.socialExternalAttribution A E D P R V U h e x z t .sadness (C.b31SadnessKeepsItsObject h b i e z x t directs same) felt
  | wants => exact C.b31DesireKeepsItsObject h b i e z x t directs same felt.2

/-- Once the imitated feeling and same-object reference are matched
on a given episode, the support step does not need to classify the
observer as neutral. Neutrality is used upstream to obtain the feeling
in one route through III.27. -/
theorem III31OnMatchedImitatedEpisode (h b e z x : F.M.Thing)
    (i : F.M.Idea) (t : F.M.Time) (s : EthicaPartIII.Stance)
    (directs : C.directsTowards h i e z t s)
    (same : K.responseOfSameKind b i x (Stance.toKind s))
    (felt : F.ImitatedFeeling A E D h x t (Stance.toKind s)) :
    F.Holds A E D h z t s ∧ C.freshSupport h e z s F.M.actualCase := by
  have copied := F.copiedStanceOnExactObject A E D P R V U K C h b e z x i t s directs same felt
  exact ⟨copied,C.b31ImitationSuppliesSupport h b i e z x t s directs same copied⟩

theorem III31Imitation (h g b e y z : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (s : EthicaPartIII.Stance) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : K.similarBodies b e) (neutral : K.neutralToward h e t)
    (depicted : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      K.depictsAffect h i e y t (Stance.toKind s))
    (directed : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      C.directsTowards h i e z t s) :
    F.Holds A E D h z t s ∧ C.freshSupport h e z s F.M.actualCase := by
  obtain ⟨i,x,rep,here,same,felt⟩ :=
    F.III27 A E D P R V U K h g b e y o t (Stance.toKind s) human actual hg
      own body affects unblocked similar neutral depicted
  exact F.III31OnMatchedImitatedEpisode A E D P R V U K C h b e z x i t s (directed i rep here) same felt

theorem III31Support (h e z : F.M.Thing) (t : F.M.Time) (s : EthicaPartIII.Stance)
    (previous : F.Holds A E D h z t s) (oldCause : C.contributionSupport h z s F.M.actualCase)
    (newCause : C.freshSupport h e z s F.M.actualCase) :
    F.Holds A E D h z t s ∧
    C.contributionSupport h z s F.M.actualCase ∧ C.freshSupport h e z s F.M.actualCase :=
  ⟨previous,oldCause,newCause⟩


theorem III31 (h g b e y z : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (s : EthicaPartIII.Stance) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : K.similarBodies b e) (neutral : K.neutralToward h e t)
    (depicted : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      K.depictsAffect h i e y t (Stance.toKind s))
    (directed : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      C.directsTowards h i e z t s)
    (previous : F.Holds A E D h z t s) (oldCause : C.contributionSupport h z s F.M.actualCase) :
    F.Holds A E D h z t s ∧
    C.contributionSupport h z s F.M.actualCase ∧ C.freshSupport h e z s F.M.actualCase := by
  have result := F.III31Imitation A E D P R V U K C h g b e y z o t s human actual hg own body
    affects unblocked similar neutral depicted directed
  exact F.III31Support A E D P R V U K C h e z t s previous oldCause result.2

theorem strictCaseGrowthRequiresNewCase (p q : F.M.Case → Prop) :
    (∃ c, F.M.isCase c ∧ ¬ p c ∧ (p c ∨ q c)) ↔
    (∃ c, F.M.isCase c ∧ ¬ p c ∧ q c) :=
  ⟨fun ⟨c,ok,notOld,cover⟩ => ⟨c,ok,notOld,cover.resolve_left notOld⟩,
   fun ⟨c,ok,notOld,new⟩ => ⟨c,ok,notOld,.inr new⟩⟩

def OpposedOnSameObject (h z : F.M.Thing) (t : F.M.Time) : Prop :=
  F.Holds A E D h z t .loves ∧ F.Holds A E D h z t .hates

theorem III31Conflict (h z : F.M.Thing) (t : F.M.Time) :
    (F.Holds A E D h z t .loves → F.Holds A E D h z t .hates → F.OpposedOnSameObject A E D h z t) ∧
    (F.Holds A E D h z t .hates → F.Holds A E D h z t .loves → F.OpposedOnSameObject A E D h z t) :=
  ⟨fun old copied => ⟨old,copied⟩,fun old copied => ⟨copied,old⟩⟩

structure DesiredAgreement where
  agreeingOutcome : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → EthicaPartIII.Stance → Prop
  aimsAtAgreement : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → EthicaPartIII.Stance → Prop
  b31cOutcomeAimConcernsAgreement :
    ∀ h e z v t s, agreeingOutcome e z v t s → Q.aimsToProduce h v t →
      aimsAtAgreement h e z t s

include V in
theorem III31c (J : DesiredAgreement F A P R Q) (h g b e z v x : F.M.Thing)
    (o : F.M.Operation) (t : F.M.Time) (s : EthicaPartIII.Stance)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body v)
    (affects : A.imagination.affectAt b v o t) (unblocked : ¬ A.imagination.blocksPresence h v t)
    (joy : F.Felt A E D h x t .joy) (source : E.attributesExternally h v x t)
    (means : J.agreeingOutcome e z v t s) : J.aimsAtAgreement h e z t s :=
  J.b31cOutcomeAimConcernsAgreement h e z v t s means
    (F.III28Promote A E D P R V Q h g b v x o t human finite hg own body affects unblocked joy source)

structure ExclusiveHolding where
  depictsRivalEnjoyment : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  exclusivePossession : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  obstructsCoEnjoyment : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  aimsToEndHolding : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b32ExclusiveEnjoymentIsImaginedAsObstacle :
    ∀ h e z t, F.Holds A E D h z t .loves → depictsRivalEnjoyment h e z t →
      exclusivePossession h e z → ∃ p, obstructsCoEnjoyment h e z p t ∧
      F.AffectiveOrientation A E D h p t .sadness
  b32AimConcernsHolding :
    ∀ h e z obstacle t, obstructsCoEnjoyment h e z obstacle t → Q.aimsToRemove h obstacle t →
      aimsToEndHolding h e z t

theorem III32RemoveObstacle (J : ExclusiveHolding F A E D P R Q) (h g b e z p x v : F.M.Thing)
    (op ov : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body p) (outcomeBody : F.N.Body v)
    (affects : A.imagination.affectAt b p op t) (unblocked : ¬ A.imagination.blocksPresence h p t)
    (outcomeAffects : A.imagination.affectAt b v ov t) (outcomeOpen : ¬ A.imagination.blocksPresence h v t)
    (obstruction : J.obstructsCoEnjoyment h e z p t)
    (hate : F.AffectiveOrientation A E D h p t .sadness)
    (loss : V.destroyedImage .exclude h p x t) (source : E.attributesExternally h v x t)
    (outcome : Q.removalOutcome h v p t) :
    J.aimsToEndHolding h e z t :=
  J.b32AimConcernsHolding h e z p t obstruction
    (F.III28Remove A E D P R V Q h g b p x v op ov t human finite hg own body outcomeBody
      affects unblocked outcomeAffects outcomeOpen hate loss source outcome)


theorem III32 (J : ExclusiveHolding F A E D P R Q) (h g b e y z : F.M.Thing)
    (oe : F.M.Operation) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e oe t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : K.similarBodies b e) (neutral : K.neutralToward h e t)
    (depicted : ∀ i, F.N.occurrenceRepresentedBy i b oe → A.imagination.presentsAsHere h e i t →
      K.depictsAffect h i e y t .joy)
    (directed : ∀ i, F.N.occurrenceRepresentedBy i b oe → A.imagination.presentsAsHere h e i t →
      C.directsTowards h i e z t .loves)
    (rival : J.depictsRivalEnjoyment h e z t) (onlyOne : J.exclusivePossession h e z)
    (practicalImage : ∀ p, J.obstructsCoEnjoyment h e z p t →
      ∃ x v op ov, F.N.Body p ∧ F.N.Body v ∧
        A.imagination.affectAt b p op t ∧ ¬ A.imagination.blocksPresence h p t ∧
        A.imagination.affectAt b v ov t ∧ ¬ A.imagination.blocksPresence h v t ∧
        V.destroyedImage .exclude h p x t ∧ E.attributesExternally h v x t ∧ Q.removalOutcome h v p t) :
    J.aimsToEndHolding h e z t := by
  have love := (F.III31Imitation A E D P R V U K C h g b e y z oe t .loves human finite.1 hg own body
    affects unblocked similar neutral depicted directed).1
  obtain ⟨p,obstructs,hate⟩ := J.b32ExclusiveEnjoymentIsImaginedAsObstacle h e z t love rival onlyOne
  obtain ⟨x,v,op,ov,bp,bv,ap,openedP,av,openedV,loss,source,outcome⟩ := practicalImage p obstructs
  exact F.III32RemoveObstacle A E D P R V Q J h g b e z p x v op ov t human finite hg own bp bv
    ap openedP av openedV obstructs hate loss source outcome

/-- Having an exclusive entitlement excludes shared holding at one
time. A rival's holding at another time is not itself obstruction.
Neither conclusion introduces the agent's intention to remove anyone. -/
theorem III32ExcludesConcurrentHolding
    (holds : F.M.Thing → F.M.Thing → F.M.Time → Prop) (h e z : F.M.Thing) (t u : F.M.Time)
    (different : h ≠ e)
    (exclusive : ∀ s x y, holds x z s → holds y z s → x = y)
    (rivalHere : holds e z t) (candidateLater : holds h z u) :
    ¬ holds h z t ∧ t ≠ u :=
  ⟨fun same => different (exclusive t h e same rivalHere),
    fun eq => different (exclusive t h e (eq.symm ▸ candidateLater) rivalHere)⟩

structure ReciprocalAim where
  seeksJoyWithSelfAsCause : F.M.Thing → F.M.Thing → F.M.Time → Prop
  prioritizesBeloved : F.M.Thing → F.M.Thing → F.M.Time → Prop
  creditsSelfInOtherJoy : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b33ImageEffortGivesPriority :
    ∀ h e t, F.Holds A E D h e t .loves → R.tendsTowardImage h e t → prioritizesBeloved h e t
  b33PromotedJoyIncludesSelfAsCause :
    ∀ h e v t, prioritizesBeloved h e t → Q.aimsToProduce h v t →
      creditsSelfInOtherJoy h e v t → seeksJoyWithSelfAsCause h e t
 
def ReciprocalAim.seeksOtherLove (J : ReciprocalAim F A E D P R Q)
    (h e : F.M.Thing) (t : F.M.Time) : Prop :=
  J.seeksJoyWithSelfAsCause h e t

include V in
theorem III33 (J : ReciprocalAim F A E D P R Q) (h g b e v : F.M.Thing)
    (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (love : F.Holds A E D h e t .loves) (promotesOtherJoy : Q.aimsToProduce h v t)
    (throughSelf : J.creditsSelfInOtherJoy h e v t) :
    ReciprocalAim.seeksOtherLove F A E D P R Q J h e t := by
  have toward := F.lovedImageEffort A E D P R V h g b e o t human finite hg own body affects unblocked love
  exact J.b33PromotedJoyIncludesSelfAsCause h e v t
    (J.b33ImageEffortGivesPriority h e t love toward) promotesOtherJoy throughSelf

section PresentedReciprocity

variable (J : EarlierScopedImitation F A E D)

/-- Keep both support records for the same object and actual case.
No cardinality, magnitude, or independent efficient cause follows. -/
theorem III31JoyAtEarlierNeutrality
    (old added : F.M.Case → Prop)
    (h g b e y z : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : J.similarInThisOperation b e o) (neutral : F.NoEarlierLoveOrHate A E D h e t)
    (neutralCause : F.NoEarlierLoveOrHate A E D h z t)
    (represented : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      J.depictsAffect h i e y t .joy ∧ J.depictsCause h i e z t)
    (prior : old F.M.actualCase)
    (admission : F.AffectiveOrientation A E D h z t .joy → added F.M.actualCase) :
    F.AffectiveOrientation A E D h z t .joy ∧ old F.M.actualCase ∧ added F.M.actualCase := by
  have joy := F.III27c1JoyAtEarlierNeutrality A E D J h g b e y z o t human actual hg
    own body affects unblocked similar neutral neutralCause represented
  exact ⟨joy,prior,admission joy⟩

variable (P' : QualitativeParallelPower F) (R' : PresentedImageEffort F A P')
    (V' : PresentedFateLaws F A E D P' R')

/-- Working toward the other's joy and hoping to be considered its
cause are separate intentions. No conclusion about the other mind's
actual affection follows from either. -/
structure PresentedReciprocalAim (Q' : PresentedPracticalAim F A P' R') where
  intendsJoyWhichIsAscribedToSelf : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  meansToOtherJoy : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  seeksOtherLove : F.M.Thing → F.M.Thing → F.M.Time → Prop
  sameMeansCarriesReciprocalIntention :
    ∀ h e v t, R'.tendsTowardImage h e t → Q'.aimsToProduce h v t → meansToOtherJoy h e v t →
      intendsJoyWhichIsAscribedToSelf h e v t → seeksOtherLove h e t

include V' in
theorem III33Presented (Q' : PresentedPracticalAim F A P' R')
    (B : PresentedReciprocalAim F A P' R' Q') (h g b e v : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (love : F.AffectiveOrientation A E D h e t .joy) (promotes : Q'.aimsToProduce h v t)
    (means : B.meansToOtherJoy h e v t) (credited : B.intendsJoyWhichIsAscribedToSelf h e v t) :
    B.seeksOtherLove h e t :=
  B.sameMeansCarriesReciprocalIntention h e v t
    (F.lovedPresentedImageEffort A E D P' R' V' h g b e o t human finite hg own body affects unblocked love)
    promotes means credited

end PresentedReciprocity

end EthicaClosed.ThroughIIIEmbodied
#print axioms EthicaClosed.ThroughIIIEmbodied.III31
#print axioms EthicaClosed.ThroughIIIEmbodied.III31Imitation
#print axioms EthicaClosed.ThroughIIIEmbodied.III31Support
#print axioms EthicaClosed.ThroughIIIEmbodied.strictCaseGrowthRequiresNewCase
#print axioms EthicaClosed.ThroughIIIEmbodied.III31Conflict
#print axioms EthicaClosed.ThroughIIIEmbodied.III31c
#print axioms EthicaClosed.ThroughIIIEmbodied.III32
#print axioms EthicaClosed.ThroughIIIEmbodied.III33

#print axioms EthicaClosed.ThroughIIIEmbodied.III31OnMatchedImitatedEpisode
