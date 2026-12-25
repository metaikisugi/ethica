import Ethica.PartII.SharedBodyKnowledgeModel
import Ethica.PartII.II22II23
import Ethica.PartII.II20II21

namespace EthicaPartII.Audit
open EthicaPartI.Audit

/-- One first-order union and its iterates. Merely representing the
    existence of some other object does not enter this relation. -/
def episodeUnion (i x : Nat) : Prop :=
  i = x ∧ ∃ k : Nat, x = 4 + 10 * k

def episodeReflection : ReflectiveBridges episodeII where
  unionOfIdeaAndThing := episodeUnion
  b20ComprehensiveThoughtSuppliesReflectiveCandidate := by
    intro g a root h j hg ha ht full actual human primary
    let n : Nat := j
    exact ⟨n+10,false,rfl,trivial,trivial⟩
  b21ActualObjectAndPerceptionSupportFirstUnion := by
    intro h b j primary direct rj hb cover
    exact ⟨EthicaTarget.existence.inj rj,0,direct.2⟩
  b21PreservesSameUnionUnderOneLevelOfReflection := by
    intro b j i un rj ri _
    change Nat at b j i
    obtain ⟨eq,k,hk⟩ := un
    have e : (i : Nat) = (j : Nat) + 10 := EthicaTarget.existence.inj ri
    refine ⟨e,k+1,?_⟩
    change (j : Nat)+10 = 4 + 10*(k+1)
    have hb : (b : Nat) = 4+10*k := hk
    have je : (j : Nat) = (b : Nat) := eq
    omega

theorem primaryAndReflectionAreDistinctAndUnited :
    episodeII.directMindObject (3 : Nat) (4 : Nat) ∧
    episodeReflection.unionOfIdeaAndThing (4 : Nat) (4 : Nat) ∧
    episodeReflection.unionOfIdeaAndThing (14 : Nat) (episodeII.ideaMode (4 : Nat)) ∧
    (4 : Nat) ≠ 14 := by
  obtain ⟨b,j,db,primary,rj,un,i,ri,_,reflect⟩ :=
    Extended.II21 perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
      episodeIIMindConstitution oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges
      oneMindBodyBridges episodeReflection (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have hb : b = (4 : Nat) := db.2
  have hj : j = (4 : Nat) := primary.1
  subst b
  subst j
  have hi : i = (14 : Nat) := EthicaTarget.existence.inj ri
  subst i
  exact ⟨db,un,reflect,by decide⟩

theorem actualReflectedPrimaryHasFormalPredecessor :
    perceptionBase.ideatum (14 : Nat) = .existence (episodeII.ideaMode (4 : Nat)) ∧
    ∃ p : perceptionBase.Idea,
      perceptionBase.causes (episodeII.ideaMode p) (.existence (episodeII.ideaMode (14 : Nat))) := by
  obtain ⟨j,i,hj,ri,_,_,hp⟩ :=
    Extended.II20 perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
      episodeIIMindConstitution episodeIIFiniteIdeas episodeReflection
      (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have ej : j = (4 : Nat) := hj.1
  subst j
  have ei : i = (14 : Nat) := EthicaTarget.existence.inj ri
  subst i
  exact ⟨ri,hp⟩

theorem concreteII20AlignsOneEdgeButNotRenewal :
    (episodeII.ideaConnection (5 : Nat) (4 : Nat) ↔
      episodeII.ideaConnection (15 : Nat) (14 : Nat)) ∧
    episodeII.ideaConnection (8 : Nat) (4 : Nat) ∧
    ¬ episodeII.ideaConnection (18 : Nat) (14 : Nat) := by
  refine ⟨?_,renewalCauseIsNotOperativePredecessor.1,?_⟩
  · apply Extended.II20AlignedLocalOrder perceptionBaseExtended episodeIIExtended
      (5 : Nat) (15 : Nat) (4 : Nat) (14 : Nat) (5 : Nat) (4 : Nat) (15 : Nat) (14 : Nat)
      rfl rfl rfl rfl
    exact ⟨fun _ => .inr ⟨by decide,.inl rfl⟩,fun _ => .inr ⟨by decide,.inl rfl⟩⟩
  · rintro (zero | ⟨_,next | ⟨bad,_⟩⟩)
    · exact (by decide : (18 : Nat) ≠ 0) zero
    · exact (by decide : (18 : Nat) ≠ 15) next
    · exact (by decide : (14 : Nat) ≠ 4) bad


theorem episodeMetaperception : MetaperceptionBridges episodeII episodeReflection where
  b22AffectionPerceptHasActualReflectiveIdea := by
    intro h b o i db repr perc
    have eq : i = (3 : Nat) := repr.1
    subst i
    exact ⟨(13 : Nat),rfl,trivial⟩
  b22ReflectiveScopeIsSameSubject := by
    intro h b o j r i k db primary ju rr ru repr divine rk actual
    have eq : i = (3 : Nat) := repr.1
    subst i
    exact ⟨.inr (EthicaTarget.existence.inj rk),db.1⟩

def episodeSelfKnowledge :
    SelfKnowledge episodeII episodeBodyParts episodeAffection episodeImagination episodeBodyKnowledge where
  knowsSelf h := episodeII.perceivesOccurrenceIdea h (13 : Nat)
  directSelfKnowledge h :=
    ∃ b, episodeII.directMindObject h b ∧ episodeBodyKnowledge.directBodyKnowledge h b
  b23AlignedDirectScope := by
    intro h b db ⟨other,db',kd⟩
    exact (db'.2.trans db.2.symm) ▸ kd
  b23SelfKnowledgeIsDirectOrThroughBodilyAffection := by
    intro h b db ks
    exact .inr ⟨false,(3 : Nat),db.2,⟨rfl,db.2⟩,⟨.inl rfl,db.1⟩⟩
  b23ReflectionOnBodilyAffectionCountsAsSelfKnowledge := by
    intro h b o i k db repr seen own rk meta
    have eq : i = (3 : Nat) := repr.1
    subst i
    have next : k = (13 : Nat) := EthicaTarget.existence.inj rk
    exact next ▸ meta

theorem actualSelfKnowledgeThroughReflectionOnAffection :
    episodeSelfKnowledge.knowsSelf (3 : Nat) ∧ ¬ episodeSelfKnowledge.directSelfKnowledge (3 : Nat) := by
  obtain ⟨b,db,neverDirect,_⟩ :=
    Extended.II23 perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
      episodeIIMindConstitution oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges
      oneMindBodyBridges episodeMotion episodeBodyParts episodeSixBodyPostulates episodeAffection
      episodeImagination episodeBodyKnowledge episodeSelfKnowledge
      (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  obtain ⟨x,dx,throughAffection⟩ :=
    Extended.II23ViaReflection perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
      episodeIIMindConstitution oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges
      oneMindBodyBridges episodeReflection episodeMetaperception episodeMotion episodeInteraction
      episodeBodyParts episodeAffection episodeImagination episodeBodyKnowledge episodeSelfKnowledge
      (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have hx : x = (4 : Nat) := dx.2
  subst x
  exact ⟨throughAffection (8 : Nat) false ⟨rfl,rfl⟩ rfl,neverDirect⟩


/-- Knowing an affection reflectively does not make its subject
    perceive the higher-order idea of the constitutive body-idea. -/
theorem occurrenceReflectionDoesNotAddConstitutiveReflection :
    episodeII.perceivesOccurrenceIdea (3 : Nat) (13 : Nat) ∧
    perceptionBase.ideatum (13 : Nat) = .existence (episodeII.ideaMode (3 : Nat)) ∧
    ¬ episodeII.perceivesOccurrenceIdea (3 : Nat) (14 : Nat) := by
  refine ⟨actualSelfKnowledgeThroughReflectionOnAffection.1,rfl,?_⟩
  intro p
  exact p.1.elim (by decide : (14 : Nat) ≠ 3) (by decide : (14 : Nat) ≠ 13)

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.primaryAndReflectionAreDistinctAndUnited
#print axioms EthicaPartII.Audit.actualReflectedPrimaryHasFormalPredecessor
#print axioms EthicaPartII.Audit.concreteII20AlignsOneEdgeButNotRenewal
#print axioms EthicaPartII.Audit.actualSelfKnowledgeThroughReflectionOnAffection
#print axioms EthicaPartII.Audit.occurrenceReflectionDoesNotAddConstitutiveReflection
