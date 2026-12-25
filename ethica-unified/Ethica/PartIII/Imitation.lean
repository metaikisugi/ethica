import Ethica.PartIII.SocialResponse

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W}
variable {J : ImaginationVocabulary Q} {E : AffectiveRecall J}
variable {D : AssociatedPower E} {V : PreservationImages D}

structure EvaluationBridges (B : SocialBridges V) where
  triesToAffirm : M.Thing → M.Thing → M.Thing → M.Time → Prop
  triesToDeny : M.Thing → M.Thing → M.Thing → M.Time → Prop
  representedAspect : M.Thing → M.Thing → M.Thing → M.Time → Prop
  b25FavorsPositiveImage :
    ∀ h e x t, representedAspect h e x t → D.Benefit h x t → triesToAffirm h e x t
  b25ExcludesNegativeImage :
    ∀ h e x t, representedAspect h e x t → D.Harm h x t → triesToDeny h e x t

namespace EvaluationBridges
variable {B : SocialBridges V} (K : EvaluationBridges B)

theorem III25Self (h x : M.Thing) (t : M.Time) (aspect : K.representedAspect h h x t) :
    (D.Benefit h x t → K.triesToAffirm h h x t) ∧
    (D.Harm h x t → K.triesToDeny h h x t) :=
  ⟨K.b25FavorsPositiveImage h h x t aspect,K.b25ExcludesNegativeImage h h x t aspect⟩

theorem III25 (h e x : M.Thing) (n : Nat) (t : M.Time) (love : D.Loves h e t)
    (aspect : K.representedAspect h e x t) :
    (B.imaginesBenefit h e x n t → K.triesToAffirm h e x t) ∧
    (B.imaginesHarm h e x n t → K.triesToDeny h e x t) :=
  ⟨fun i => K.b25FavorsPositiveImage h e x t aspect ((SocialBridges.III21 V B h e x n t love).1 i),
   fun i => K.b25ExcludesNegativeImage h e x t aspect ((SocialBridges.III21 V B h e x n t love).2 i)⟩

theorem III26 (h e x : M.Thing) (n : Nat) (t : M.Time) (hate : D.Hates h e t)
    (aspect : K.representedAspect h e x t) :
    (B.imaginesHarm h e x n t → K.triesToAffirm h e x t) ∧
    (B.imaginesBenefit h e x n t → K.triesToDeny h e x t) :=
  ⟨fun i => K.b25FavorsPositiveImage h e x t aspect ((SocialBridges.III23 V B h e x n t hate).1 i),
   fun i => K.b25ExcludesNegativeImage h e x t aspect ((SocialBridges.III23 V B h e x n t hate).2 i)⟩
end EvaluationBridges

structure ImitationBridges (D : AssociatedPower E) (R : AffectionContent W) where
  similarBodies : M.Thing → M.Thing → Prop
  noPriorAffectToward : M.Thing → M.Thing → M.Time → Prop
  imagePresentsAffect : M.Thing → M.Idea → M.Thing → M.Thing → M.Time → Prop
  bodyAffectionOfKind : M.Thing → M.Idea → M.Thing → AssociatedPower.Kind → Prop
  b27InvolvedSimilarNaturesHaveSimilarAffect :
    ∀ h b e i y t k, N.directMindObject h b → similarBodies b e →
      R.ideaInvolvesBodyNature i b → R.ideaInvolvesBodyNature i e →
      imagePresentsAffect h i e y t → D.HasKind k e y t →
      ∃ x, bodyAffectionOfKind b i x k
  b27PresentingAffectRegistersItsMentalKind :
    ∀ h b e i x t k, N.directMindObject h b → noPriorAffectToward h e t →
      N.perceivesOccurrenceIdea h i → J.presentsAsHere h e i t →
      bodyAffectionOfKind b i x k → D.HasKind k h x t

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}
variable (R : AffectionContent W) (K : ImitationBridges D R)

theorem III27 (L : InteractionLaws W)
    (h b e y : S.val.val.Thing) (i : S.val.val.Idea) (o : S.val.val.Operation)
    (t : S.val.val.Time) (k : AssociatedPower.Kind)
    (db : T.val.val.directMindObject h b) (sim : K.similarBodies b e)
    (neutral : K.noPriorAffectToward h e t)
    (joint : W.jointlyDeterminesEffect b e o) (repr : T.val.val.occurrenceRepresentedBy i b o)
    (seen : T.val.val.perceivesOccurrenceIdea h i) (image : J.presentsAsHere h e i t)
    (has : K.imagePresentsAffect h i e y t) (felt : D.HasKind k e y t) :
    ∃ x, K.bodyAffectionOfKind b i x k ∧ D.HasKind k h x t := by
  obtain ⟨own,external⟩ := EthicaPartII.Extended.II16 S T W L R b e o i joint repr
  obtain ⟨x,response⟩ := K.b27InvolvedSimilarNaturesHaveSimilarAffect h b e i y t k db sim own external has felt
  exact ⟨x,response,K.b27PresentingAffectRegistersItsMentalKind h b e i x t k db neutral seen image response⟩
end Extended

/-- The contradiction concerns the *same* affect contribution. It does
    not preclude opposed contributions arriving by different routes. -/
theorem III27c2_sameContribution {B : SocialBridges V}
    (h e x : M.Thing) (n : Nat) (t : M.Time) (sad : D.Harm h x t)
    (image : B.imaginesHarm h e x n t) : ¬ D.Hates h e t :=
  fun hate => by
    have pos := (((SocialBridges.III23 V B h e x n t hate).1 image).2)
    have neg := sad.2
    omega

/-- Matching the represented objects' relevant descriptions does not
    make their subjects' affective valence equal without a further law. -/
theorem analogyWithOpposedResponse :
    ∃ feature : Bool → Nat, ∃ valence : Bool → Int,
      feature false = feature true ∧ 0 < valence false ∧ valence true < 0 :=
  ⟨fun _ => 0, fun b => if b then -1 else 1, rfl, by decide, by decide⟩

end EthicaPartIII
#print axioms EthicaPartIII.EvaluationBridges.III25
#print axioms EthicaPartIII.EvaluationBridges.III26
#print axioms EthicaPartIII.Extended.III27
#print axioms EthicaPartIII.III27c2_sameContribution
