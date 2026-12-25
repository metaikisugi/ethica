import Ethica.Closed.FeatureAttributeSeparation

namespace EthicaOriginalLocal
open EthicaPartI EthicaPartII EthicaPartII.Audit EthicaClosed.Audit

def localV04Appearance (o : Bool) : IdeaCoordinate :=
  if o then Sum.inl 3 else Sum.inl 8

def localV04V : EthicaPartII.Vocabulary featureBase := { featureEpisode with
  occurrenceRepresentedBy := fun i b o => i = localV04Appearance o ∧ b = (4 : Nat) }

def localV04PartCommon : CommonalityVocabulary localV04V :=
  ⟨featureCommon.hasFeature, featureCommon.partOf, featureCommon.featureConceivedWhenBearerIs⟩

def localV04FeatureIdea (q : IdeaCoordinate) (a : Nat) : Prop :=
  q = Sum.inr 4 ∧ a = 4

/-- One occurrence supplies access to a common aspect of that same
occurrence; the second still has an idea but no adequately grasped
aspect indexed by the occurrence. Universal body membership of a
feature is not changed. -/
def localV04About (q : IdeaCoordinate) (b : Nat) (o : Bool) : Prop :=
  b = 4 ∧ (q = localV04Appearance o ∨ (o = false ∧ q = Sum.inr 4))

theorem localV04ExactCoverage :
    ∀ o, localV04V.objectOccurrence (4 : Nat) o ∧
      ∃ i, localV04V.occurrenceRepresentedBy i (4 : Nat) o ∧
        localV04V.perceivesOccurrenceIdea (3 : Nat) i ∧ localV04About i 4 o := by
  intro o
  refine ⟨rfl,localV04Appearance o,⟨rfl,rfl⟩,?_,⟨rfl,.inl rfl⟩⟩
  cases o
  · exact ⟨.inl rfl,rfl⟩
  · exact ⟨.inr (.inl rfl),rfl⟩

theorem localV04ClearFeature :
    ∃ q, localV04FeatureIdea q 4 ∧
      localV04V.perceivesOccurrenceIdea (3 : Nat) q ∧ localV04V.AdequateIdea q := by
  obtain ⟨q,tag,seen,adequate,_⟩ := featureProjectionFromThisAffection.2
  exact ⟨q,tag,seen,adequate⟩

/-- CNR 8485–8489. The common feature is genuinely shared, every
occurrence is perceived, and that feature is adequately perceived.
It even provides a clear aspect of one of the bodily occurrences.
Those facts alone leave open whether the very same feature can be
used to form a clear concept of a second, particular occurrence. -/
theorem v04UniversalCommonNotionNeedNotBeAboutEveryPerceivedOccurrence :
    localV04V.Body (4 : Nat) ∧ localV04V.directMindObject (3 : Nat) (4 : Nat) ∧
    CommonInFamily localV04V localV04PartCommon localV04V.Body (4 : Nat) ∧
    (∀ q, localV04FeatureIdea q 4 → localV04V.AdequateIdea q) ∧
    (∀ o, localV04V.objectOccurrence (4 : Nat) o ∧
      ∃ i, localV04V.occurrenceRepresentedBy i (4 : Nat) o ∧
        localV04V.perceivesOccurrenceIdea (3 : Nat) i ∧ localV04About i 4 o) ∧
    (∃ q, localV04FeatureIdea q 4 ∧ localV04About q 4 false ∧
      localV04V.perceivesOccurrenceIdea (3 : Nat) q ∧ localV04V.AdequateIdea q) ∧
    ¬ ∃ q, localV04About q 4 true ∧ localV04V.AdequateIdea q := by
  obtain ⟨q,common,seen,adequate⟩ := localV04ClearFeature
  refine ⟨featureOwnBody,⟨rfl,rfl⟩,featureCommonToBodies,?_,localV04ExactCoverage,
    ⟨q,common,⟨rfl,.inr ⟨rfl,common.1⟩⟩,seen,adequate⟩,?_⟩
  · intro p represents
    exact (represents.1.trans common.1.symm).symm ▸ adequate
  · rintro ⟨p,about,ad⟩
    rcases about.2 with i | not
    · have eq : p = (Sum.inl 3 : IdeaCoordinate) := i
      subst p
      exact (ad (Sum.inr 99) trivial).elim (fun w => w.1 rfl) (fun w => w rfl)
    · exact Bool.noConfusion not.1

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v04UniversalCommonNotionNeedNotBeAboutEveryPerceivedOccurrence
