import Ethica.Closed.ReciprocalImages
import Ethica.PartIII.Strength

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
variable (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
variable (V : ImaginedFates F A E D P R) (U : SocialImageTransfer F A E D P R V)
variable (K : ImitationConditions F A E D P R V U)
variable (Q : PracticalIntent F A P R)

structure EsteemComparison (J : ReciprocalAim F A E D P R Q) where
  strongerDepictedLove : F.M.Thing → F.M.Thing → Prop
  strongerAid : F.M.Thing → F.M.Thing → Prop
  strongerSelfJoy : F.M.Thing → F.M.Thing → Prop
  depictsLove : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  aidInEpisode : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  seesJoyAsDueToSelf : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b34ReceivedLoveSupportsAim :
    ∀ h e x t, ReciprocalAim.seeksOtherLove F A E D P R Q J h e t → depictsLove h e x t →
      ∃ a, aidInEpisode h e x a t
  b34MoreLoveGivesGreaterAid :
    ∀ h e x y a b t, strongerDepictedLove y x → aidInEpisode h e x a t →
      aidInEpisode h e y b t → strongerAid b a
  b34AidProducesAttributedJoy :
    ∀ h e x a t, aidInEpisode h e x a t →
      ∃ j, F.Felt A E D h j t .joy ∧ seesJoyAsDueToSelf h e j t
  b34GreaterAidYieldsGreaterJoy :
    ∀ h e x y a b j k t, strongerAid b a → aidInEpisode h e x a t → aidInEpisode h e y b t →
      F.Felt A E D h j t .joy → seesJoyAsDueToSelf h e j t →
      F.Felt A E D h k t .joy → seesJoyAsDueToSelf h e k t → strongerSelfJoy k j

theorem III34 (J : ReciprocalAim F A E D P R Q) (G : EsteemComparison F A E D P R Q J)
    (h e x y : F.M.Thing) (t : F.M.Time)
    (aim : ReciprocalAim.seeksOtherLove F A E D P R Q J h e t)
    (lo : G.depictsLove h e x t) (hi : G.depictsLove h e y t)
    (more : G.strongerDepictedLove y x) :
    ∃ j k, F.Felt A E D h j t .joy ∧ G.seesJoyAsDueToSelf h e j t ∧
      F.Felt A E D h k t .joy ∧ G.seesJoyAsDueToSelf h e k t ∧ G.strongerSelfJoy k j := by
  obtain ⟨a,aidA⟩ := G.b34ReceivedLoveSupportsAim h e x t aim lo
  obtain ⟨b,aidB⟩ := G.b34ReceivedLoveSupportsAim h e y t aim hi
  obtain ⟨j,joyJ,selfJ⟩ := G.b34AidProducesAttributedJoy h e x a t aidA
  obtain ⟨k,joyK,selfK⟩ := G.b34AidProducesAttributedJoy h e y b t aidB
  exact ⟨j,k,joyJ,selfJ,joyK,selfK,G.b34GreaterAidYieldsGreaterJoy h e x y a b j k t
    (G.b34MoreLoveGivesGreaterAid h e x y a b t more aidA aidB) aidA aidB joyJ selfJ joyK selfK⟩

structure RivalBond where
  previouslyExclusive : F.M.Thing → F.M.Thing → F.M.Time → Prop
  depictsEqualOrCloserBond : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b35BondFrustrationWithAttribution :
    ∀ h loved rival t, F.AffectiveOrientation A E D h loved t .joy →
      previouslyExclusive h loved t → depictsEqualOrCloserBond h loved rival t →
      ∃ x, F.Felt A E D h x t .sadness ∧ E.attributesExternally h loved x t ∧ D.elicited h rival x t

theorem III35 (J : RivalBond F A E D) (B : OpposingExclusion F A E D P R V)
    (h g b loved rival y : F.M.Thing) (o : F.M.Operation) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g) (own : F.N.directMindObject h b)
    (body : F.N.Body rival) (affects : A.imagination.affectAt b rival o t)
    (unblocked : ¬ A.imagination.blocksPresence h rival t)
    (love : F.AffectiveOrientation A E D h loved t .joy)
    (exclusive : J.previouslyExclusive h loved t) (joined : J.depictsEqualOrCloserBond h loved rival t)
    (enjoys : U.depictsJoy .exclude h rival y t) :
    F.AffectiveOrientation A E D h loved t .sadness ∧ F.AffectiveOrientation A E D h rival t .sadness ∧
      F.Felt A E D h y t .sadness := by
  obtain ⟨x,sad,belovedCause,rivalCue⟩ := J.b35BondFrustrationWithAttribution h loved rival t love exclusive joined
  have hated := F.III15c A E D h rival x t .sadness sad rivalCue
  exact ⟨⟨x,sad,belovedCause⟩,hated,(F.III23Direction A E D P R V U B h g b rival y o t
    human finite hg own body affects unblocked hated).2 enjoys⟩

structure RecurrenceOfCircumstance (h b e d : F.M.Thing) (t : F.M.Time) where
  u : F.M.Time
  first : F.M.Operation
  second : F.M.Operation
  cueResponse : F.M.Thing
  targetResponse : F.M.Thing
  body : F.N.Body d
  different : d ≠ e
  ordered : F.N.timeNoLater u t
  left : A.imagination.affectAt b e first u
  right : A.imagination.affectAt b d second u
  cx : E.cue e cueResponse
  cy : E.cue d targetResponse
  hx : E.experienced h cueResponse u
  hy : E.experienced h targetResponse u
  current : E.experienced h cueResponse t
  replay : A.imagination.returnedFromTrace b e t
  allowed : ¬ A.imagination.blocksPresence h d t
  source : E.efficientSource e cueResponse
  neutral : D.contribution h cueResponse t = .neutral
  indirect : ¬ E.efficientSource e targetResponse
  joyful : D.contribution h targetResponse t = .joy

theorem III36 (As : AssociationBridges A.humanBody A.imagination)
    (h g b e d : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (s : RecurrenceOfCircumstance F A E D h b e d t) :
    ∃ y, F.Felt A E D h y t .joy ∧ E.attributesExternally h e y t ∧ ¬ E.efficientSource e y := by
  obtain ⟨felt,elicited,indirect⟩ := F.III15 A E D As h g b e d s.cueResponse s.targetResponse s.u t s.first s.second
    human finite.1 hg own s.body s.different s.ordered s.left s.right s.cx s.cy s.hx s.hy s.current s.replay
    s.allowed s.source s.neutral s.indirect
  exact ⟨s.targetResponse,⟨felt,s.joyful⟩,D.b15IdeaAccompanies h e s.targetResponse t elicited,indirect⟩

include V in
theorem III36PromoteCircumstance (As : AssociationBridges A.humanBody A.imagination)
    (h g b e d : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (s : RecurrenceOfCircumstance F A E D h b e d t)
    (episode : PresentImageEpisode F A h b e t) :
    Q.aimsToProduce h e t := by
  obtain ⟨x,joy,source,_⟩ := F.III36 A E D As h g b e d t human finite hg own s
  exact F.III28Promote A E D P R V Q h g b e x episode.operation t human finite hg own
    episode.body episode.occurs episode.openImage joy source


section PresentedRecurrence
variable (P' : QualitativeParallelPower F) (R' : PresentedImageEffort F A P')
    (V' : PresentedFateLaws F A E D P' R')
include V' in
theorem III36PresentedCircumstance (Q' : PresentedPracticalAim F A P' R')
    (As : AssociationBridges A.humanBody A.imagination)
    (h g b e d : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (s : RecurrenceOfCircumstance F A E D h b e d t)
    (episode : PresentImageEpisode F A h b e t)
    (available : Q'.sameResultAvailable h e t) :
    Q'.aimsToProduce h e t ∧
      ∃ x, F.Felt A E D h x t .joy ∧ E.attributesExternally h e x t ∧ ¬ E.efficientSource e x := by
  obtain ⟨x,joy,source,indirect⟩ := F.III36 A E D As h g b e d t human finite hg own s
  exact ⟨F.III28PresentedPromote A E D P' R' V' Q' h g b e episode.operation t human finite hg own
    episode.body episode.occurs episode.openImage ⟨x,joy,source⟩ available,
    x,joy,source,indirect⟩

/-- The corollary transfers grief along the protected image of
the very circumstance recalled. It needs neither an achieved
restoration nor identification of the idea's target with a
bodily modification. The destructive image is a distinct premise. -/
theorem III36cPresented (As : AssociationBridges A.humanBody A.imagination)
    (h g b e d x : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (s : RecurrenceOfCircumstance F A E D h b e d t)
    (episode : PresentImageEpisode F A h b e t)
    (loss : V'.destroyedImage .protect h e x t) :
    F.Felt A E D h x t .sadness := by
  obtain ⟨y,joy,ascribed,_⟩ := F.III36 A E D As h g b e d t human finite hg own s
  exact (F.III19Presented A E D P' R' V' h g b e x episode.operation t
    human finite hg own episode.body episode.occurs episode.openImage ⟨y,joy,ascribed⟩).2 loss

end PresentedRecurrence

/- Pointwise recovery of each earlier circumstance for which a
present association and an episode of its image are provided.
It does not imply joint feasibility or simultaneous realization. -/
include V in
theorem III36Bundle (As : AssociationBridges A.humanBody A.imagination)
    (h g b d : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (earlier : F.M.Thing → Prop)
    (recalled : ∀ e, earlier e → RecurrenceOfCircumstance F A E D h b e d t)
    (image : ∀ e, earlier e → PresentImageEpisode F A h b e t) :
    ∀ e, earlier e → Q.aimsToProduce h e t :=
  fun e prior => F.III36PromoteCircumstance A E D P R V Q As h g b e d t human finite hg own
    (recalled e prior) (image e prior)

theorem III36c (h g b e d x : F.M.Thing) (t : F.M.Time)
    (As : AssociationBridges A.humanBody A.imagination)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (s : RecurrenceOfCircumstance F A E D h b e d t)
    (episode : PresentImageEpisode F A h b e t) (loss : V.destroyedImage .protect h e x t) :
    F.Felt A E D h x t .sadness := by
  obtain ⟨y,joy,source,_⟩ := F.III36 A E D As h g b e d t human finite hg own s
  exact (F.III19 A E D P R V h g b e x episode.operation t human finite hg own
    episode.body episode.occurs episode.openImage ⟨y,joy,source⟩).2 loss

/-- Composition of two ordinal links. No numerical strength scale,
proportionality, or converse is required. -/
theorem III37 {X Y Z : Type} [LT X] [LT Y] [LT Z] (impact : X → Y) (effort : Y → Z)
    (impactStrict : ∀ a b, a < b → impact a < impact b)
    (effortStrict : ∀ a b, a < b → effort a < effort b)
    {a b : X} (more : a < b) : effort (impact a) < effort (impact b) :=
  effortStrict _ _ (impactStrict _ _ more)

end EthicaClosed.ThroughIIIEmbodied
#print axioms EthicaClosed.ThroughIIIEmbodied.III34
#print axioms EthicaClosed.ThroughIIIEmbodied.III35
#print axioms EthicaClosed.ThroughIIIEmbodied.III36
#print axioms EthicaClosed.ThroughIIIEmbodied.III36PromoteCircumstance
#print axioms EthicaClosed.ThroughIIIEmbodied.III36c
#print axioms EthicaClosed.ThroughIIIEmbodied.III37
#print axioms EthicaClosed.ThroughIIIEmbodied.III36Bundle

#print axioms EthicaClosed.ThroughIIIEmbodied.III36cPresented
