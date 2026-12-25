import Ethica.Closed.V31ThinRoutes
import Ethica.Closed.EternalKnowledge
namespace EthicaPartV.AspectKnowledge
open EthicaPartII

/-- Subject-level restriction of the epistemic interpretation.
The eternal-aspect support structure itself is unchanged. -/
def keepSubjects {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
    {R : EternalAspect N} (K : AspectKnowledge R) (keep : M.Thing → Prop) :
    AspectKnowledge R where
  understandsThingUnderEternity h x i := keep h ∧ K.understandsThingUnderEternity h x i
  throughBodilyDuration h x i := keep h ∧ K.throughBodilyDuration h x i
  throughBodilyEssence h x i := keep h ∧ K.throughBodilyEssence h x i
  knowsGodThrough h g i := keep h ∧ K.knowsGodThrough h g i
  knowsInGodAndThrough h g i := keep h ∧ K.knowsInGodAndThrough h g i
  b29TemporalGroundAloneCannotExplainThisNecessity h x i rec dur :=
    K.b29TemporalGroundAloneCannotExplainThisNecessity h x i rec.2 dur.2
  b29ExhaustiveConstitutiveRoutes h x b e i rec direct necessity eternal part := by
    rcases K.b29ExhaustiveConstitutiveRoutes h x b e i rec.2 direct necessity eternal part with dur | ess
    · exact .inl ⟨rec.1,dur⟩
    · exact .inr ⟨rec.1,ess⟩
  b30RecognizingDivineDependenceInSameIdea h b g i j hg self body ess inGod thH thB := by
    obtain ⟨known,inThrough⟩ :=
      K.b30RecognizingDivineDependenceInSameIdea h b g i j hg self.2 body.2 ess.2 inGod thH thB
    exact ⟨⟨self.1,known⟩,⟨self.1,inThrough⟩⟩

end EthicaPartV.AspectKnowledge

namespace EthicaClosed.ThroughVEternalKnowledge

/-- The restriction changes no Part I–IV fields, eternal-aspect
support data, or actual inference relation. -/
def restrictRecognizingSubjects (F : ThroughVEternalKnowledge) (keep : F.M.Thing → Prop) :
    ThroughVEternalKnowledge :=
  { F with aspectKnowledge := F.G.keepSubjects keep }

theorem restrictSubjectsPreservesSupportAndDerivation (F : ThroughVEternalKnowledge)
    (keep : F.M.Thing → Prop) :
    (F.restrictRecognizingSubjects keep).toThroughVEternal = F.toThroughVEternal ∧
    (F.restrictRecognizingSubjects keep).derivation = F.derivation := ⟨rfl,rfl⟩

end EthicaClosed.ThroughVEternalKnowledge

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : ThroughIIConstitution)

/-- The actual-encounter route to an adequate attribute seed does not
need a recognition-under-eternity input. It still needs the very body
and external cause, plus the explicit reading of the common feature
as an attribute. Hence this route alone does not identify the seed
as arising from a specifically eternal standpoint. -/
theorem V31AttributeSeedFromOccurrenceAlone
    (Q : EssenceInvolvementBridges F.N) (C : F.ScopedEncounterContent)
    (D : F.ScopedFeatureProjection Q C) (R : F.AttributeSeedReading D)
    (h b e : F.M.Thing) (o : F.M.Operation) (image : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (external : F.N.Body e) (cause : F.M.causes e (.operation b o))
    (rep : F.N.occurrenceRepresentedBy image b o) (seen : F.N.perceivesOccurrenceIdea h image) :
    ∃ g a k, F.M.God g ∧ F.M.AttributeOf a g ∧ R.representsAttributeEssence g a k ∧
      F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k := by
  obtain ⟨g,hg,_,_,_,_,_⟩ := F.ownBodyAndMindDependOnSameGod h b human actual direct
  obtain ⟨u,j,body,finite,_,tag,_,unique,_⟩ := F.II13 h g human actual hg
  have eq : b = u := unique b direct
  subst b
  obtain ⟨_,_,_,k,feature,kSeen,kAdequate⟩ :=
    F.II46ThroughScopedEncounter Q C D h g u u e o j image hg finite tag body external cause rep seen
  obtain ⟨a,atG,contents⟩ := R.align g k hg feature
  exact ⟨g,a,k,hg,atG,contents,kSeen,kAdequate⟩

end EthicaClosed.ThroughIIConstitution

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII
variable (F : ThroughIIIEmbodied)

/-- Conditional positive control: the actual occurrence, reading of
the attribute seed, and a matching derivation/trace suffice for
ordinary adequate cause. Compare V.31's additional qua-eternal
qualification, which is not a conclusion of this theorem. -/
theorem V31OrdinaryCauseThroughOccurrenceOnly
    (Q : EssenceInvolvementBridges F.N) (C : F.C.ScopedEncounterContent)
    (P : F.C.ScopedFeatureProjection Q C) (R : F.C.AttributeSeedReading P)
    (D : DerivationBridges F.N) (A : ScopedAgencyLaws F.affect)
    (h b e : F.M.Thing) (o : F.M.Operation) (image : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (external : F.N.Body e) (cause : F.M.causes e (.operation b o))
    (rep : F.N.occurrenceRepresentedBy image b o) (seen : F.N.perceivesOccurrenceIdea h image)
    (realized : ∀ g a k, F.M.God g → R.representsAttributeEssence g a k →
      F.N.perceivesOccurrenceIdea h k → F.N.AdequateIdea k →
      ∃ q, D.followsInMind [k] q h ∧ A.causedThroughIdea h q (F.N.ideaMode q)) :
    ∃ g a k q, F.M.God g ∧ F.M.AttributeOf a g ∧
      R.representsAttributeEssence g a k ∧ D.followsInMind [k] q h ∧
      F.N.AdequateIdea q ∧ F.affect.AdequateCause h (F.N.ideaMode q) := by
  obtain ⟨g,a,k,hg,atG,contents,access,adequate⟩ :=
    F.C.V31AttributeSeedFromOccurrenceAlone Q C P R h b e o image
      human actual direct external cause rep seen
  obtain ⟨q,step,trace⟩ := realized g a k hg contents access adequate
  obtain ⟨_,good,modeCause⟩ := F.V31ThinAdequateCauseOfTracedMode D A h k q
    human actual access adequate step trace
  exact ⟨g,a,k,q,hg,atG,contents,step,good,modeCause⟩

end EthicaClosed.ThroughIIIEmbodied
