import Ethica.Closed.ReflectivePerception

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : ThroughIIConstitution) (A : AffectionLayer F)

/-- A reading of mediated self-awareness by a reflected perception
of one's own bodily affection; it does not posit an adequate
account of the self's essence. -/
def HasOwnReflectedAffection (h b : F.M.Thing) (o : F.M.Operation) : Prop :=
  ∃ i k, F.N.objectOccurrence b o ∧ F.N.occurrenceRepresentedBy i b o ∧
    F.N.perceivesOccurrenceIdea h i ∧ A.content.ideaInvolvesBodyNature i b ∧
    F.M.ideatum k = .existence (F.N.ideaMode i) ∧ F.N.perceivesOccurrenceIdea h k

theorem II23OwnReflectedAffectionWitness (R : ReflectionLayer F)
    (K : MetaperceptionBridges F.N R.links) (h g b e : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) (god : F.M.God g)
    (own : F.N.directMindObject h b) (o : F.M.Operation)
    (joint : A.motion.jointlyDeterminesEffect b e o) (occ : F.N.objectOccurrence b o) :
    F.HasOwnReflectedAffection A h b o := by
  obtain ⟨d,ownD,meta⟩ := F.II22 R K h g human actual god
  obtain ⟨_,_,_,_,_,_,_,unique,_⟩ := F.II13 h g human actual god
  have same := (unique d ownD).trans (unique b own).symm
  obtain ⟨i,k,rep,_,seen,rk,_,_,_,seenK,_⟩ := meta o (same.symm ▸ occ)
  have rep' : F.N.occurrenceRepresentedBy i b o := same ▸ rep
  have nature := (Extended.II16 F.toThroughII.I F.toThroughII.II A.motion
    A.interaction A.content b e o i joint rep').1
  exact ⟨i,k,occ,rep',seen,nature,rk,seenK⟩

end EthicaClosed.ThroughIIConstitution
#print axioms EthicaClosed.ThroughIIConstitution.II23OwnReflectedAffectionWitness
