import Ethica.Closed.IntellectualLoveAspects
import Ethica.PartV.Freedom

namespace EthicaClosed.ThroughVEternalKnowledge
open EthicaPartII EthicaPartV
variable (F : EthicaClosed.ThroughVEternalKnowledge)

/-- The bridge concerns one body's principal episode, under explicitly
intuitive grounds. The episode-to-idea relation is not eternal status. -/
structure PrincipalLoveGrounds (J : DivineFeatureContext F)
    (R : IntuitiveCausalLaws F J) (L : IntuitiveJoyLaws F J R) where
  practical : EthicaPartIV.Vocabulary F.E.toThroughIVVirtue.toThroughIIIPersistence.affect
  utility : EthicaPartIV.BodilyUtility practical
  preparation : BodilyFreedom utility L.love
  locatesIntuitiveDerivation :
    ∀ h b g e a seed, F.N.directMindObject h b → F.M.God g →
      preparation.principalLoveEpisode h g e → R.attributeEssence g a seed →
      F.N.AdequateIdea seed →
      ∃ q x, F.derivation.followsInMind [seed] q h ∧ R.explainsSingularEssence q x ∧
        preparation.intellectualAspectOf e q

/-- IV.38 and the two preparatory laws give a capacity for order.
    This part of the route neither identifies a principal love episode
    nor constructs an intuitive derivation. -/
theorem V39OrderingBeforePrincipalEpisode (J : DivineFeatureContext F)
    (R : IntuitiveCausalLaws F J) (L : IntuitiveJoyLaws F J R) (K : PrincipalLoveGrounds F J R L)
    (h b x y : F.M.Thing) (greater : K.utility.bodilyRange b x < K.utility.bodilyRange b y) :
    K.preparation.relativelyFreeOfBadPassion h ∧ K.preparation.canOrderBodilyAffections h := by
  obtain ⟨benefit,harm,rank⟩ := EthicaPartIV.IV38 K.utility h b x y greater
  have unimpeded := K.preparation.b39UtilityOfRangeDiminishesBadPassion h x y benefit harm rank
  exact ⟨unimpeded,K.preparation.b39ReducedInterferenceAllowsOrdering h unimpeded⟩

/-- The same direct body, God, episode and intuitive derivation survive
through the two branches. IV.38 does not supply an intuitive episode. -/
theorem V39WithIntuitiveWitness (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (K : PrincipalLoveGrounds F J R L)
    (h b x y : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (greater : K.utility.bodilyRange b x < K.utility.bodilyRange b y)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    K.preparation.principalPartEternal h ∧
      ∃ g a seed e q target, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
        K.preparation.principalLoveEpisode h g e ∧ K.preparation.intellectualAspectOf e q ∧
        F.derivation.followsInMind [seed] q h ∧ R.explainsSingularEssence q target ∧
        F.N.AdequateIdea q ∧ IntellectuallyLoves L.love h g q ∧ L.love.eternalLoveAspect q := by
  have ordered := (F.V39OrderingBeforePrincipalEpisode J R L K h b x y greater).2
  obtain ⟨g,a,seed,hg,adequate,attributeGround,eternalRoute⟩ :=
    F.V33WithAdequateConclusion J R L S h b self episode human actual direct selfEternal bodyEternal
  have related := K.preparation.b39OrderingSuppliesReference h g ordered
  obtain ⟨e,principal⟩ := K.preparation.b39GodReferenceMakesThisLovePrincipal h g related
  obtain ⟨q,target,derived,explained,aspect⟩ :=
    K.locatesIntuitiveDerivation h b g e a seed direct hg principal attributeGround adequate
  obtain ⟨clear,_,intellectual,eternal⟩ := eternalRoute q target derived explained
  exact ⟨K.preparation.b39EternalAspectRetainsPrincipality h g e q principal aspect eternal,
    ⟨g,a,seed,e,q,target,hg,adequate,attributeGround,principal,aspect,derived,explained,
      clear,intellectual,eternal⟩⟩

theorem V39 (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (K : PrincipalLoveGrounds F J R L)
    (h b x y : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (greater : K.utility.bodilyRange b x < K.utility.bodilyRange b y)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    K.preparation.principalPartEternal h ∧
      ∃ g e q, F.M.God g ∧ K.preparation.principalLoveEpisode h g e ∧
        K.preparation.intellectualAspectOf e q ∧ IntellectuallyLoves L.love h g q ∧
        L.love.eternalLoveAspect q := by
  obtain ⟨eternalPart,g,_,_,e,q,_,hg,_,_,principal,aspect,_,_,_,love,eternal⟩ :=
    F.V39WithIntuitiveWitness J R L S K h b x y self episode human actual direct greater
      selfEternal bodyEternal
  exact ⟨eternalPart,⟨g,e,q,hg,principal,aspect,love,eternal⟩⟩

/-- A local countermodel: even the existence of an eternal intellectual
act and a principal episode in the same carrier does not link them. -/
theorem principalAndEternalNeedNotHaveSameWitness :
    ∃ principal eternal : Bool → Prop,
      (∃ e, principal e) ∧ (∃ e, eternal e) ∧ ¬ ∃ e, principal e ∧ eternal e :=
  ⟨(· = true), (· = false), ⟨true,rfl⟩, ⟨false,rfl⟩,
    fun ⟨_, p,e⟩ => Bool.noConfusion (p.symm.trans e)⟩

end EthicaClosed.ThroughVEternalKnowledge

#print axioms EthicaClosed.ThroughVEternalKnowledge.V39
#print axioms EthicaClosed.ThroughVEternalKnowledge.principalAndEternalNeedNotHaveSameWitness
