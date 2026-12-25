import Ethica.PartIII.Reversal

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W}
variable {J : ImaginationVocabulary Q} {E : AffectiveRecall J} {D : AssociatedPower E}
variable {V : PreservationImages D} {R : AffectionContent W}
variable {K : ImitationBridges D R} {B : ConductBridges V}

structure GratitudeBridges (C : ReciprocityBridges B K) where
  expectedAcknowledgment : M.Thing → M.Thing → M.Thing → M.Time → Prop
  performedFavor : M.Thing → M.Thing → M.Time → Prop
  hopesForGlory : M.Thing → M.Thing → M.Time → Prop
  regardsAsUngrateful : M.Thing → M.Thing → M.Time → Prop
  b42ReciprocityOrGloryValuesAcknowledgment :
    ∀ h e x t, expectedAcknowledgment h e x t →
      (C.AimsAtReciprocity h e t ∨ hopesForGlory h e t) → D.Loves h x t
  b42IngratitudeImagesLossOfAcknowledgment :
    ∀ h e x t, performedFavor h e t → expectedAcknowledgment h e x t →
      regardsAsUngrateful h e t → ∃ y, V.picturesDestroyed h x y t

namespace GratitudeBridges
variable {C : ReciprocityBridges B K} (G : GratitudeBridges C)
theorem III42 (h e x : M.Thing) (t : M.Time) (done : G.performedFavor h e t)
    (expects : G.expectedAcknowledgment h e x t) (judges : G.regardsAsUngrateful h e t)
    (motive : C.AimsAtReciprocity h e t ∨ G.hopesForGlory h e t) :
    ∃ y, V.picturesDestroyed h x y t ∧ D.Harm h y t := by
  obtain ⟨y,loss⟩ := G.b42IngratitudeImagesLossOfAcknowledgment h e x t done expects judges
  exact ⟨y,loss,(V.III19 h x y t (G.b42ReciprocityOrGloryValuesAcknowledgment h e x t expects motive)).1 loss⟩
end GratitudeBridges

def retainedHate (prior opposingLove : Nat) : Nat := prior - opposingLove

theorem III43 (prior fresh opposingLove : Nat)
    (added : 0 < fresh) (dominates : prior < opposingLove) :
    prior < prior + fresh ∧ retainedHate prior opposingLove = 0 := by
  constructor
  · omega
  · exact Nat.sub_eq_zero_of_le (Nat.le_of_lt dominates)

theorem noGuaranteedExtinctionIfLoveIsPositiveButWeaker :
    ∃ h l, 0 < l ∧ 0 < retainedHate h l :=
  ⟨2,1,by decide,by decide⟩

def transformedLove (incoming relief : Nat) : Nat := incoming + relief

theorem III44 (prior incoming relief : Nat) (overcome : prior < incoming) (addedRelief : 0 < relief) :
    retainedHate prior incoming = 0 ∧ incoming < transformedLove incoming relief :=
  ⟨(III43 prior relief incoming addedRelief overcome).2, by unfold transformedLove; omega⟩

structure ThirdPartyBridges (S : SocialBridges V) where
  representsHatredToward : M.Thing → M.Thing → M.Thing → M.Time → Prop
  b45RepresentsBelovedAsSaddenedByHatred :
    ∀ h loved outsider t, representsHatredToward h outsider loved t → D.Hates loved outsider t →
      ∃ x n, S.imaginesHarm h loved x n t ∧ E.attributesExternally h outsider x t

namespace ThirdPartyBridges
variable {S : SocialBridges V} (G : ThirdPartyBridges S) (U : AttributedReciprocity K)
theorem III45 (h loved outsider : M.Thing) (t : M.Time)
    (love : D.Loves h loved t) (image : G.representsHatredToward h outsider loved t)
    (neutral : K.noPriorAffectToward loved outsider t)
    (reverseImage : U.imaginesDirectedHate loved outsider t)
    (noOwn : ¬ U.believesOwnCause loved outsider t) (remaining : U.soleAlternativeCause loved outsider t) :
    D.Hates h outsider t := by
  obtain ⟨x,n,harm,attribution⟩ := G.b45RepresentsBelovedAsSaddenedByHatred h loved outsider t image
    (U.III40 loved outsider t neutral reverseImage noOwn remaining)
  exact ⟨x,(SocialBridges.III21 V S h loved x n t love).2 harm,attribution⟩
end ThirdPartyBridges

/-- Descriptive model of an observer's overgeneralization, not an inference
    about what a member of the class did or what treatment is justified. -/
theorem III46
    (member : M.Thing → M.Thing → Prop)
    (h original label y : M.Thing) (t : M.Time)
    (namedCause : E.attributesExternally h original y t)
    (cueReady : E.attributesExternally h original y t → D.elicitedBy h original y t)
    (commonCue : ∀ z, member z label → E.cue z label)
    (named : member original label) :
    ((D.Benefit h y t → D.Loves h original t) ∧ (D.Harm h y t → D.Hates h original t)) ∧
    ∀ z, member z label → ImaginesAt Q J h z t →
      (D.Benefit h y t → D.Loves h z t) ∧ (D.Harm h y t → D.Hates h z t) := by
  refine ⟨⟨fun joy => ⟨y,joy,namedCause⟩,fun sad => ⟨y,sad,namedCause⟩⟩,?_⟩
  intro z inClass image
  have transferred := D.transferAlongSharedFeature h original z label y t (cueReady namedCause)
    (commonCue original named) (commonCue z inClass) image
  have attributed := D.noticeAssociatedSource h z y t transferred
  exact ⟨fun joy => ⟨y,joy,attributed⟩,fun sad => ⟨y,sad,attributed⟩⟩
end EthicaPartIII
#print axioms EthicaPartIII.GratitudeBridges.III42
#print axioms EthicaPartIII.III43
#print axioms EthicaPartIII.III44
#print axioms EthicaPartIII.ThirdPartyBridges.III45
#print axioms EthicaPartIII.III46
