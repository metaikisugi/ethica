import Ethica.Closed.CommonUnderstanding

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII

variable (F : EthicaClosed.ThroughIIConstitution)
variable (A : AffectionLayer F)

/-- The existence of a proper shared notion does not require a
rule extending its adequacy to every readout labeled as common. -/
theorem II38cWithoutReadoutTransfer (S : CommonalityVocabulary F.N)
    (R : CommonNotionBridges F.N S A.content)
    (L : InitialPhysicsLaws A.motion) (M₀ : BodyMotionBridges A.motion)
    (g : F.M.Thing) (hg : F.M.God g) :
    ∃ a, ∀ h, F.N.human h → F.M.Exists h →
      ∃ i, R.isIdeaOfFeature i a ∧ F.N.perceivesOccurrenceIdea h i ∧ F.N.AdequateIdea i := by
  obtain ⟨a,_,extended,all⟩ :=
    Extended.bodyLemma2 F.toThroughII.I F.toThroughII.II A.motion L M₀ g hg
  have common := R.b38cSharedExtensionGivesPartWholeFeature a extended (fun x hx => (all x hx).1)
  refine ⟨R.extensionFeature a,?_⟩
  intro h human actual
  obtain ⟨b,_,body,_,_,_,own,_,_⟩ := F.II13 h g human actual hg
  obtain ⟨e,o,be,joint,_,via⟩ :=
    R.b38cAccessToAnAffectionThroughThisExtension h b a human own body extended (all b body).1
  obtain ⟨i,rep,_,_,seen,_,_⟩ := F.II16Perceived A h g b e human actual hg own be o joint
  exact F.commonFeatureAtPercept A.motion A.interaction A.content S R F.N.Body
    (R.extensionFeature a) h b e o i common body be joint via rep seen

end EthicaClosed.ThroughIIConstitution
#print axioms EthicaClosed.ThroughIIConstitution.II38cWithoutReadoutTransfer
