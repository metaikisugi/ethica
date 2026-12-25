import Ethica.Closed.DivineKnowledgeAndVolition

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII

variable (F : ThroughIIConstitution)

/-- An encounter can depend on the nature of the affected body
without that body producing its own modification. Keep formal
content and the external productive edge as separate inputs. -/
structure ScopedEncounterContent where
  involves : F.M.Idea → F.M.Thing → Prop
  patientContent :
    ∀ b o i, F.N.Body b → F.N.occurrenceRepresentedBy i b o → involves i b
  externalContent :
    ∀ b e o i, F.N.occurrenceRepresentedBy i b o →
      F.M.dependsForKnowledge (.operation b o) e →
      F.M.includesInKnowledge (.operation b o) e → involves i e

theorem II16FromPatientAndExternalCause (C : ScopedEncounterContent F)
    (b e : F.M.Thing) (o : F.M.Operation) (i : F.M.Idea)
    (physical : F.N.Body b) (rep : F.N.occurrenceRepresentedBy i b o)
    (cause : F.M.causes e (.operation b o)) : C.involves i b ∧ C.involves i e := by
  obtain ⟨depends,includes⟩ := EthicaPartI.Core.A4 F.I.val e (.operation b o) cause
  exact ⟨C.patientContent b o i physical rep,C.externalContent b e o i rep depends includes⟩

/-- The replacement II.47 interface identifies an actual
encounter and tracks a mark of common content to an adequate
feature idea. Neither patient self-production nor an arbitrary
conclusion of intuitive knowledge is a field. -/
structure ScopedFeatureProjection (Q : EssenceInvolvementBridges F.N)
    (C : ScopedEncounterContent F) where
  common : CommonalityVocabulary F.N
  divineFeature : F.M.Thing → F.M.Thing
  reflectsFeature : F.M.Idea → F.M.Thing → Prop
  carriesFeature : F.M.Idea → F.M.Thing → Prop
  commonAtBothScales :
    ∀ g j, Q.involvesEternalInfiniteDivineEssence j g →
      CommonInFamily F.N common F.N.Body (divineFeature g)
  markFromContent :
    ∀ g b e o i, common.hasFeature (divineFeature g) b →
      common.hasFeature (divineFeature g) e →
      F.N.occurrenceRepresentedBy i b o → C.involves i b → C.involves i e →
      carriesFeature i (divineFeature g)
  featureExtraction :
    ∀ h i a, F.N.perceivesOccurrenceIdea h i → carriesFeature i a →
      ∃ k, reflectsFeature k a ∧ F.N.perceivesOccurrenceIdea h k ∧
        (∀ m, F.N.genuineIntrinsicIdeaMark m → F.N.hasIntrinsicIdeaMark k m)

/-- Only the global II.47 adapter needs an encounter for every
actual human with a direct body. -/
structure ScopedDivineFeatureLaws (Q : EssenceInvolvementBridges F.N)
    (C : ScopedEncounterContent F) extends ScopedFeatureProjection F Q C where
  actualEncounter :
    ∀ h b, F.N.human h → F.N.directMindObject h b → F.N.Body b →
      ∃ e o, F.N.Body e ∧ F.M.causes e (.operation b o) ∧ F.N.objectOccurrence b o

/-- The local II.46 inference only needs this actual encounter.
The all-human encounter-existence field is used by the II.47
adapter, not by this local inference. -/
theorem II46ThroughScopedEncounter (Q : EssenceInvolvementBridges F.N)
    (C : ScopedEncounterContent F) (D : ScopedFeatureProjection F Q C)
    (h g x b e : F.M.Thing) (o : F.M.Operation) (j i : F.M.Idea)
    (hg : F.M.God g) (finite : F.M.FiniteDeterminate x) (tag : F.M.ideatum j = .existence x)
    (body : F.N.Body b) (external : F.N.Body e)
    (cause : F.M.causes e (.operation b o)) (rep : F.N.occurrenceRepresentedBy i b o)
    (seen : F.N.perceivesOccurrenceIdea h i) :
    C.involves i b ∧ C.involves i e ∧ Q.involvesEternalInfiniteDivineEssence j g ∧
      ∃ k, D.reflectsFeature k (D.divineFeature g) ∧ F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k := by
  obtain ⟨bodyNature,externalNature⟩ := F.II16FromPatientAndExternalCause C b e o i body rep cause
  obtain ⟨_,_,_,_,_,divine⟩ := F.II45 Q g x j hg finite tag
  have common := D.commonAtBothScales g j divine
  have mark := D.markFromContent g b e o i (common.1 b body) (common.1 e external) rep bodyNature externalNature
  exact ⟨bodyNature,externalNature,divine,D.featureExtraction h i (D.divineFeature g) seen mark⟩

theorem II47ThroughScopedEncounter (Q : EssenceInvolvementBridges F.N)
    (C : ScopedEncounterContent F) (D : ScopedDivineFeatureLaws F Q C)
    (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b j e o i k, F.N.directMindObject h b ∧ F.N.primaryIdeaFor j h ∧
      F.M.causes e (.operation b o) ∧ F.N.occurrenceRepresentedBy i b o ∧ F.N.perceivesOccurrenceIdea h i ∧
      C.involves i b ∧ C.involves i e ∧ Q.involvesEternalInfiniteDivineEssence j g ∧
      D.reflectsFeature k (D.divineFeature g) ∧ F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k := by
  obtain ⟨b,j,body,finite,primary,tag,own,_,perception⟩ := F.II13 h g human actual hg
  obtain ⟨e,o,external,cause,occurs⟩ := D.actualEncounter h b human own body
  obtain ⟨i,rep,_,_,seen⟩ := perception o occurs
  obtain ⟨bodyNature,externalNature,divine,k,kFeature,kSeen,kMarks⟩ :=
    F.II46ThroughScopedEncounter Q C D.toScopedFeatureProjection h g b b e o j i hg finite tag body external cause rep seen
  exact ⟨b,j,e,o,i,k,own,primary,cause,rep,seen,bodyNature,externalNature,divine,kFeature,kSeen,kMarks⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.II16FromPatientAndExternalCause
#print axioms EthicaClosed.ThroughIIConstitution.II47ThroughScopedEncounter

#print axioms EthicaClosed.ThroughIIConstitution.II46ThroughScopedEncounter
