import Ethica.Closed.AffectionPerception

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : ThroughIIConstitution) (A : AffectionLayer F)

/-- The inference uses the independent contributor choice at the
    primary body only, not at every receptive part of a human body. -/
theorem II16c1AlongActualContributorFamily (h g b : F.M.Thing) (human : F.N.human h)
    (actual : F.M.Exists h) (god : F.M.God g) (own : F.N.directMindObject h b)
    (ext : Fin A.humanBody.minDiversity → F.M.Thing)
    (acts : Fin A.humanBody.minDiversity → F.M.Operation)
    (hits : ∀ a, F.N.Body (ext a) ∧ ext a ≠ b ∧ A.motion.jointlyDeterminesEffect b (ext a) (acts a))
    (inj : ∀ a c, ext a = ext c → a = c) :
    AtLeast F.M.Thing A.humanBody.minDiversity (fun e => e ≠ b ∧ ∃ o i,
      F.N.occurrenceRepresentedBy i b o ∧ F.M.Exists (F.N.ideaMode i) ∧
      F.N.perceivesOccurrenceIdea h i ∧ A.content.ideaInvolvesBodyNature i b ∧
      A.content.ideaInvolvesBodyNature i e) := by
  refine ⟨ext,fun a => ?_,inj⟩
  obtain ⟨i,rep,live,_,seen,inside,outside⟩ :=
    F.II16Perceived A h g b (ext a) human actual god own (hits a).1 (acts a) (hits a).2.2
  exact ⟨(hits a).2.1,acts a,i,rep,live,seen,inside,outside⟩

end EthicaClosed.ThroughIIConstitution
#print axioms EthicaClosed.ThroughIIConstitution.II16c1AlongActualContributorFamily
