import Ethica.Closed.DistortedSelfKnowledge

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)

structure CompanyResponse (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
    (C : AssertiveImageEffort F A E D P R) where
  sustainsThisImage : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  judgesAccurately : F.M.Thing → F.M.Thing → F.M.Time → Prop
  resistsCorrection : F.M.Thing → F.M.Thing → F.M.Time → Prop
  avoids : F.M.Thing → F.M.Thing → F.M.Time → Prop
  flatteringCompanyBringsAttributedJoy :
    ∀ h f x t, C.affirmsOf h h x t → sustainsThisImage h f x t →
      ∃ y, F.Felt A E D h y t .joy ∧ E.attributesExternally h f y t
  resistedCorrectionBringsAttributedSadness :
    ∀ h k x t, C.affirmsOf h h x t → judgesAccurately k h t → resistsCorrection h k t →
      ∃ y, F.Felt A E D h y t .sadness ∧ E.attributesExternally h k y t
  rejectsThisSadCompany :
    ∀ h k x t, C.affirmsOf h h x t → judgesAccurately k h t → resistsCorrection h k t →
      F.AffectiveOrientation A E D h k t .sadness → avoids h k t

theorem IV57 (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
    (C : AssertiveImageEffort F A E D P R) (L : CompanyResponse F A E D P R C)
    (S : SelfEstimateOrder F) (h g b f k x : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (episode : PresentImageEpisode F A h b x t)
    (image : C.predicatedOf h h x t) (over : S.valuesSelfExcessively h)
    (bySelfLove : S.excessDueToSelfLove h x t) (joy : F.Felt A E D h x t .joy)
    (flattery : L.sustainsThisImage h f x t)
    (candor : L.judgesAccurately k h t) (resists : L.resistsCorrection h k t) :
    DistortedEstimate F A E D S h .above ∧ F.AffectiveOrientation A E D h f t .joy ∧
      F.AffectiveOrientation A E D h k t .sadness ∧ L.avoids h k t := by
  have nurtures := (F.effortFromPredicatedImage A E D P R C h g b h x t human finite hg own episode image).1 joy
  have love : F.AffectiveOrientation A E D h f t .joy :=
    L.flatteringCompanyBringsAttributedJoy h f x t nurtures flattery
  have hate : F.AffectiveOrientation A E D h k t .sadness :=
    L.resistedCorrectionBringsAttributedSadness h k x t nurtures candor resists
  exact ⟨⟨over,x,t,bySelfLove,joy⟩,love,hate,L.rejectsThisSadCompany h k x t nurtures candor resists hate⟩

structure PraiseResponse where
  imaginesSameDeedPraised : F.M.Thing → F.M.Thing → F.M.Time → Prop
  joyConcernsSameDeed : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  imaginesPraiseBringsDeedJoy :
    ∀ h e t, imaginesSameDeedPraised h e t →
      ∃ x, joyConcernsSameDeed h e x t ∧ F.Felt A E D h x t .joy

def GloryAt (J : PraiseResponse F A E D) (h e x : F.M.Thing) (t : F.M.Time) : Prop :=
  J.imaginesSameDeedPraised h e t ∧ J.joyConcernsSameDeed h e x t ∧ F.Felt A E D h x t .joy

variable (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M) (G : ScopedAgencyLaws F.affect)
local notation "Z" => F.asPracticalAgency G W M B

structure HonourableFriendshipWish (J : PraiseResponse F A E D) where
  choosesToJoinOthersInFriendship : F.M.Thing → F.M.Thing → F.M.Time → Prop
  thisHonourableWishCanBeImaginedPraised :
    ∀ h e t, M.reasonDirects h e → choosesToJoinOthersInFriendship h e t →
      J.imaginesSameDeedPraised h e t

/-- The praise must refer to the named deed. This route does not
classify the resulting joy as the same action as that deed. -/
theorem IV58GloryForNamedRationalDeed
    (J : PraiseResponse F A E D) (L : HonourableFriendshipWish F A E D W M J)
    (h e : F.M.Thing) (t : F.M.Time) (reason : M.reasonDirects h e)
    (friendship : L.choosesToJoinOthersInFriendship h e t) :
    ∃ x, GloryAt F A E D J h e x t := by
  have praise := L.thisHonourableWishCanBeImaginedPraised h e t reason friendship
  obtain ⟨x,about,joy⟩ := J.imaginesPraiseBringsDeedJoy h e t praise
  exact ⟨x,praise,about,joy⟩

include B in
theorem IV58 (J : PraiseResponse F A E D) (L : HonourableFriendshipWish F A E D W M J)
    (h e : F.M.Thing) (i : F.M.Idea) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (seen : F.N.perceivesOccurrenceIdea h i) (cause : G.causedThroughIdea h i e)
    (adequacy : F.N.AdequateIdea i) (friendship : L.choosesToJoinOthersInFriendship h e t) :
    ∃ x, GloryAt F A E D J h e x t ∧ M.reasonDirects h e := by
  have reason := (((Z).IV24FromIdea h e i human finite seen cause).mp adequacy).1
  obtain ⟨x,glory⟩ := F.IV58GloryForNamedRationalDeed A E D W M J L h e t reason friendship
  exact ⟨x,glory,reason⟩

end EthicaClosed.ThroughIIIEmbodied
