import Ethica.Closed.AffectionPerception

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : ThroughIIConstitution) (A : AffectionLayer F)

/-- An actual observation can be associated with an internal/external
    contributor pair through a joint bodily operation. The definition
    does not require that either named body be separately perceived. -/
def CorrelatesObservedEpisode (h : F.M.Thing) (i : F.M.Idea) (b e : F.M.Thing) : Prop :=
  ∃ o, A.motion.jointlyDeterminesEffect b e o ∧ F.N.occurrenceRepresentedBy i b o ∧
    F.M.Exists (F.N.ideaMode i) ∧ F.N.perceivesOccurrenceIdea h i

/-- The operation/representation output obtained from II.16 on one
    joint episode. Its conditional projection can be used to compare
    different episodes without imposing a score on represented natures. -/
theorem II16ObservedEpisodeWithBothNatures (h g b e : F.M.Thing) (human : F.N.human h)
    (actual : F.M.Exists h) (god : F.M.God g) (own : F.N.directMindObject h b)
    (external : F.N.Body e) (o : F.M.Operation) (joint : A.motion.jointlyDeterminesEffect b e o) :
    ∃ i, F.CorrelatesObservedEpisode A h i b e ∧ A.content.ideaInvolvesBodyNature i b ∧
      A.content.ideaInvolvesBodyNature i e := by
  obtain ⟨i,rep,live,_,seen,inner,outer⟩ := F.II16Perceived A h g b e human actual god own external o joint
  exact ⟨i,⟨o,joint,rep,live,seen⟩,inner,outer⟩

end EthicaClosed.ThroughIIConstitution
#print axioms EthicaClosed.ThroughIIConstitution.II16ObservedEpisodeWithBothNatures
