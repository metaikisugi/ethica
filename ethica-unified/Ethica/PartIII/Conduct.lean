import Ethica.PartIII.Imitation

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W}
variable {J : ImaginationVocabulary Q} {E : AffectiveRecall J} {D : AssociatedPower E}
variable {V : PreservationImages D}

structure ConductBridges (V : PreservationImages D) where
  triesToPresentAsHere : M.Thing → M.Thing → M.Time → Prop
  intendsToBringAbout : M.Thing → M.Thing → M.Time → Prop
  intendsToRemove : M.Thing → M.Thing → M.Time → Prop
  actionPerformed : M.Thing → M.Thing → M.Time → Prop
  takesOwnActionAsCause : M.Thing → M.Thing → M.Thing → M.Time → Prop
  c28PositiveImaginationFavorsPresentation :
    ∀ h e x t, D.Benefit h x t → E.attributesExternally h e x t → triesToPresentAsHere h e t
  c28PresentationalEffortCoordinatesWithPractice :
    ∀ h e t, triesToPresentAsHere h e t → intendsToBringAbout h e t
  presentsRemovalAsOutcome : M.Thing → M.Thing → M.Thing → M.Time → Prop
  c28TryingForLossOfImageAimsAtRemoval :
    ∀ h e x z t, V.picturesDestroyed h e x t → presentsRemovalAsOutcome h z e t →
      intendsToBringAbout h z t → intendsToRemove h e t
  c29ActAssessedThroughModeledAffect :
    ∀ h other act y x t, E.attributesExternally other act y t →
      D.Benefit h x t ∨ D.Harm h x t → E.attributesExternally h act x t
  c29NegativeAssessmentWithholdsAction :
    ∀ h act x t, D.Harm h x t → E.attributesExternally h act x t → intendsToRemove h act t
  c30MediatedSelfAwarenessAttributesThisResponse :
    ∀ h act y x t, actionPerformed h act t → takesOwnActionAsCause h act y t →
      E.experienced h x t → takesOwnActionAsCause h act x t

namespace ConductBridges
variable (K : ConductBridges V)
theorem III28Promote (h e x : M.Thing) (t : M.Time) (joy : D.Benefit h x t)
    (source : E.attributesExternally h e x t) : K.intendsToBringAbout h e t :=
  K.c28PresentationalEffortCoordinatesWithPractice h e t
    (K.c28PositiveImaginationFavorsPresentation h e x t joy source)

theorem III28Remove (h e x z : M.Thing) (t : M.Time) (hate : D.Hates h e t)
    (image : V.picturesDestroyed h e x t) (attribution : E.attributesExternally h z x t)
    (aim : K.presentsRemovalAsOutcome h z e t) : K.intendsToRemove h e t :=
  K.c28TryingForLossOfImageAimsAtRemoval h e x z t image aim
    (K.III28Promote h z x t (V.III20 h e x t hate image) attribution)
end ConductBridges

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E} {V : PreservationImages D}
variable (R : AffectionContent W) (K : ImitationBridges D R) (B : ConductBridges V)

theorem III29 (L : InteractionLaws W)
    (h b e act y : S.val.val.Thing) (i : S.val.val.Idea) (o : S.val.val.Operation)
    (t : S.val.val.Time) (db : T.val.val.directMindObject h b) (sim : K.similarBodies b e)
    (neutral : K.noPriorAffectToward h e t)
    (joint : W.jointlyDeterminesEffect b e o) (repr : T.val.val.occurrenceRepresentedBy i b o)
    (seen : T.val.val.perceivesOccurrenceIdea h i) (image : J.presentsAsHere h e i t)
    (has : K.imagePresentsAffect h i e y t) (attribution : E.attributesExternally e act y t) :
    (D.Benefit e y t → B.intendsToBringAbout h act t) ∧
    (D.Harm e y t → B.intendsToRemove h act t) := by
  constructor
  · intro joy
    obtain ⟨x,_,imitation⟩ := III27 S T R K L h b e y i o t .joy db sim neutral joint repr seen image has joy
    exact B.III28Promote h act x t imitation
      (B.c29ActAssessedThroughModeledAffect h e act y x t attribution (Or.inl imitation))
  · intro sad
    obtain ⟨x,_,imitation⟩ := III27 S T R K L h b e y i o t .sadness db sim neutral joint repr seen image has sad
    exact B.c29NegativeAssessmentWithholdsAction h act x t imitation
      (B.c29ActAssessedThroughModeledAffect h e act y x t attribution (Or.inr imitation))

theorem III30 (L : InteractionLaws W)
    (h b e act y : S.val.val.Thing) (i : S.val.val.Idea) (o : S.val.val.Operation)
    (t : S.val.val.Time) (k : AssociatedPower.Kind)
    (db : T.val.val.directMindObject h b) (sim : K.similarBodies b e) (neutral : K.noPriorAffectToward h e t)
    (joint : W.jointlyDeterminesEffect b e o) (repr : T.val.val.occurrenceRepresentedBy i b o)
    (seen : T.val.val.perceivesOccurrenceIdea h i) (image : J.presentsAsHere h e i t)
    (has : K.imagePresentsAffect h i e y t) (felt : D.HasKind k e y t)
    (acted : B.actionPerformed h act t) (selfAttributed : B.takesOwnActionAsCause h act y t) :
    ∃ x, D.HasKind k h x t ∧ B.takesOwnActionAsCause h act x t := by
  obtain ⟨x,_,response⟩ := III27 S T R K L h b e y i o t k db sim neutral joint repr seen image has felt
  have experienced : E.experienced h x t := by cases k <;> exact response.1
  exact ⟨x,response,B.c30MediatedSelfAwarenessAttributesThisResponse h act y x t acted selfAttributed experienced⟩
end Extended

theorem III29GlobalNeutralityBlockedByPriorEpisode {R : AffectionContent W}
    (K : ImitationBridges D R) (priorInvested : M.Thing → M.Thing → M.Time → Prop)
    (h e : M.Thing) (t : M.Time)
    (globalScope : K.noPriorAffectToward h e t → ¬ priorInvested h e t)
    (prior : priorInvested h e t) : ¬ K.noPriorAffectToward h e t :=
  fun neutral => globalScope neutral prior

/-- A wish concerning a representation does not imply either an outward
    intention or an actual result without distinct assumptions. -/
theorem mentalEffortDoesNotByItselfImplyOutwardAction :
    ∃ presents intends succeeds : Bool → Prop,
      presents true ∧ ¬ intends true ∧ ¬ succeeds true :=
  ⟨fun _ => True,fun _ => False,fun _ => False,trivial,id,id⟩

end EthicaPartIII
#print axioms EthicaPartIII.ConductBridges.III28Promote
#print axioms EthicaPartIII.ConductBridges.III28Remove
#print axioms EthicaPartIII.Extended.III29
#print axioms EthicaPartIII.Extended.III30
