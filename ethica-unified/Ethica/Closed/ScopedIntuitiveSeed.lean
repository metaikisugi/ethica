import Ethica.Closed.ScopedDivineEncounter
import Ethica.Closed.EternalKnowledge

namespace EthicaClosed.ThroughVEternalKnowledge
open EthicaPartII

variable (F : ThroughVEternalKnowledge)

abbrev C₀ := F.E.constitutionLayer

/-- This is the explicit interpretation between the common
divine feature and an attribute as represented in an idea.
Adequacy of the feature idea does not assert this on its own. -/
structure ScopedAttributeContent
    {Q : EssenceInvolvementBridges F.N} {C : F.C₀.ScopedEncounterContent}
    (D : F.C₀.ScopedFeatureProjection Q C) where
  representsAttributeEssence : F.M.Thing → F.M.Attribute → F.M.Idea → Prop
  alignFeatureContent :
    ∀ g k, F.M.God g → D.reflectsFeature k (D.divineFeature g) →
      ∃ a, F.M.AttributeOf a g ∧ representsAttributeEssence g a k

/-- Keep the three tokens distinct in the signature: the token
of eternal bodily recognition, the actual changing-body image,
and the attribute seed. V.30 first identifies the same God at
which the local II.46 proof is evaluated. -/
theorem V31SeedThroughScopedII46 (Q : EssenceInvolvementBridges F.N)
    (C : F.C₀.ScopedEncounterContent) (D : F.C₀.ScopedFeatureProjection Q C)
    (R : F.ScopedAttributeContent D)
    (h b e : F.M.Thing) (o : F.M.Operation) (self episode image : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode)
    (external : F.N.Body e) (cause : F.M.causes e (.operation b o))
    (rep : F.N.occurrenceRepresentedBy image b o) (seen : F.N.perceivesOccurrenceIdea h image) :
    ∃ g a k, F.M.God g ∧ F.M.AttributeOf a g ∧ F.G.knowsGodThrough h g episode ∧
      R.representsAttributeEssence g a k ∧ F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k := by
  obtain ⟨g,hg,known,_⟩ := F.V30 h b episode self human actual direct selfEternal bodyEternal
  obtain ⟨u,j,body,finite,_,tag,_,unique,_⟩ := F.C₀.II13 h g human actual hg
  have eq : b = u := unique b direct
  subst b
  obtain ⟨_,_,_,k,feature,kSeen,kAdequate⟩ :=
    F.C₀.II46ThroughScopedEncounter Q C D h g u u e o j image hg finite tag body external cause rep seen
  obtain ⟨a,atG,contents⟩ := R.alignFeatureContent g k hg feature
  exact ⟨g,a,k,hg,atG,known,contents,kSeen,kAdequate⟩

/-- The episteme of the seed and a derivation preserve adequacy.
Producing the conclusion and explaining it sufficiently are two
additional claims about this mind and this exact formal mode. -/
structure ScopedIntuitiveCausality
    {Q : EssenceInvolvementBridges F.N} {C : F.C₀.ScopedEncounterContent}
    {D : F.C₀.ScopedFeatureProjection Q C} (R : F.ScopedAttributeContent D) where
  explainsSingularEssence : F.M.Idea → F.M.Thing → Prop
  contribution :
    ∀ h b g a seed q x, F.N.directMindObject h b → R.representsAttributeEssence g a seed →
      F.derivation.followsInMind [seed] q h → explainsSingularEssence q x →
      F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.causallyContributes h (F.N.ideaMode q)
  sufficiency :
    ∀ h b g a episode seed q, F.G.knowsGodThrough h g episode →
      F.G.throughBodilyEssence h b episode → R.representsAttributeEssence g a seed →
      F.derivation.followsInMind [seed] q h → F.N.AdequateIdea q →
      F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.clearFromCauseAlone h (F.N.ideaMode q)

theorem V31FromScopedSeedAndActualDerivation
    {Q : EssenceInvolvementBridges F.N} {C : F.C₀.ScopedEncounterContent}
    {D : F.C₀.ScopedFeatureProjection Q C} (R : F.ScopedAttributeContent D)
    (S : F.ScopedIntuitiveCausality R)
    (h b g x : F.M.Thing) (a : F.M.Attribute) (episode seed q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (known : F.G.knowsGodThrough h g episode)
    (eternalEpisode : F.G.understandsThingUnderEternity h b episode)
    (content : R.representsAttributeEssence g a seed)
    (seen : F.N.perceivesOccurrenceIdea h seed) (adequate : F.N.AdequateIdea seed)
    (step : F.derivation.followsInMind [seed] q h) (target : S.explainsSingularEssence q x) :
    F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q ∧
      F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.AdequateCause h (F.N.ideaMode q) := by
  obtain ⟨access,good⟩ := F.V31AdequacyFromSingletonDerivation h seed q human actual seen adequate step
  have scope := (F.V29 h b episode human actual eternalEpisode).2
  exact ⟨access,good,S.contribution h b g a seed q x direct content step target,
    S.sufficiency h b g a episode seed q known scope content step good⟩

end EthicaClosed.ThroughVEternalKnowledge

#print axioms EthicaClosed.ThroughVEternalKnowledge.V31SeedThroughScopedII46

#print axioms EthicaClosed.ThroughVEternalKnowledge.V31FromScopedSeedAndActualDerivation
