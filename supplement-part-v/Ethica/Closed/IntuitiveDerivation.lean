import Ethica.Closed.DivineKnowledgeAndVolition
import Ethica.Closed.EternalKnowledge
import Ethica.PartV.IntellectualLove

namespace EthicaClosed
open EthicaPartII EthicaPartV
namespace ThroughVEternalKnowledge
variable (F : ThroughVEternalKnowledge)

/-- The embodiment and common-feature premises already used by II.46
and II.47. No arbitrary token is asserted to be adequate. -/
structure DivineFeatureContext where
  motion : BodyMotion F.N
  interaction : InteractionLaws motion
  content : AffectionContent motion
  involvement : EssenceInvolvementBridges F.N
  common : CommonalityVocabulary F.N
  notions : CommonNotionBridges F.N common content
  knowledge : DivineKnowledgeBridges F.N involvement common content notions

/-- Explanatory premises for this reading of the third kind.
Knowledge about God's essence and the chosen attribute seed are
related by their content; the seed is not identified with the
particular token in which the mind recognizes its own dependence. -/
structure IntuitiveCausalLaws (J : DivineFeatureContext F) where
  attributeEssence : F.M.Thing → F.M.Attribute → F.M.Idea → Prop
  explainsSingularEssence : F.M.Idea → F.M.Thing → Prop
  seedUnderAttribute :
    ∀ h g k, F.M.God g → J.notions.isIdeaOfFeature k (J.knowledge.divineEssenceFeature g) →
      F.N.perceivesOccurrenceIdea h k → F.N.AdequateIdea k →
      ∃ a, F.M.AttributeOf a g ∧ attributeEssence g a k
  formalContribution :
    ∀ h b e episode k q x, F.N.directMindObject h b → F.E.eternal.contributesToMindEssence e h →
      F.M.ideatum e = .essence b → F.G.throughBodilyEssence h b episode →
      F.derivation.followsInMind [k] q h → explainsSingularEssence q x →
      F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.causallyContributes h (F.N.ideaMode q)
  finiteMindSufficesUnderThisAspect :
    ∀ h b e k q g a, F.G.knowsGodThrough h g e → F.G.throughBodilyEssence h b e →
      attributeEssence g a k → F.N.AdequateIdea k →
      F.derivation.followsInMind [k] q h → F.N.AdequateIdea q →
      F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.clearFromCauseAlone h (F.N.ideaMode q)

/-- The eternal body concept and the actual token used in the
recognition episode are kept distinct. The episode's bodily aspect
at which the mind recognizes divine dependence is also the one
used in the non-temporal explanation. -/
theorem V31DivineSeed (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (h b : F.M.Thing) (self perceivedBody : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b perceivedBody) :
    ∃ g a k, F.M.God g ∧ F.M.AttributeOf a g ∧ F.G.knowsGodThrough h g perceivedBody ∧
      R.attributeEssence g a k ∧ F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k := by
  obtain ⟨g,hg,known,_⟩ := F.V30 h b perceivedBody self human actual direct selfEternal bodyEternal
  obtain ⟨_,_,_,_,_,k,_,_,_,_,_,_,feature,seen,adequate⟩ :=
    F.E.constitutionLayer.II47 J.motion J.interaction J.content J.involvement
      J.common J.notions J.knowledge h g human actual hg
  obtain ⟨a,ag,aligned⟩ := R.seedUnderAttribute h g k hg feature seen adequate
  exact ⟨g,a,k,hg,ag,known,aligned,seen,adequate⟩

/-- Once the precise proximate intellectual derivation is located,
its result is adequate (II.40). Causal contribution and sufficiency
of the mental explanation are checked separately. -/
theorem V31ThroughAttributeSeed (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (h b g x : F.M.Thing) (episode seed q : F.M.Idea) (a : F.M.Attribute)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (direct : F.N.directMindObject h b) (seen : F.N.perceivesOccurrenceIdea h seed)
    (adequate : F.N.AdequateIdea seed) (known : F.G.knowsGodThrough h g episode)
    (eternalEpisode : F.G.understandsThingUnderEternity h b episode)
    (root : R.attributeEssence g a seed)
    (step : F.derivation.followsInMind [seed] q h) (target : R.explainsSingularEssence q x) :
    F.N.AdequateIdea q ∧
      F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.AdequateCause h (F.N.ideaMode q) := by
  have scope := (F.V29 h b episode human actual eternalEpisode).2
  obtain ⟨body,e,db,bodyEssence,_,_,contributes,_⟩ := F.E.V23 h g human actual hg
  obtain ⟨u,_,_,_,_,_,_,only,_⟩ :=
    F.E.constitutionLayer.II13 h g human actual hg
  have same : body = b := (only body db).trans (only b direct).symm
  have ⟨_,conclusion⟩ := F.V31AdequacyFromSingletonDerivation h seed q human actual seen adequate step
  -- The contribution hypothesis may come from the eternal idea of
  -- the same body without making it the token of bodily recognition.
  exact ⟨conclusion,
    R.formalContribution h b e episode seed q x direct contributes
      (same ▸ bodyEssence) scope step target,
    R.finiteMindSufficesUnderThisAspect h b episode seed q g a known scope root adequate step conclusion⟩

/-- There is an adequate attribute source for this divine recognition;
every singular essence actually derived from it along the indicated
path is adequately understood and explicable by the same mind in
this respect. Existence of arbitrary particular derivations is not
assumed or concluded. -/
theorem V31 (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (h b : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    ∃ g a seed, F.M.God g ∧ F.M.AttributeOf a g ∧ F.N.AdequateIdea seed ∧
      R.attributeEssence g a seed ∧ F.G.knowsGodThrough h g episode ∧
      ∀ q x, F.derivation.followsInMind [seed] q h → R.explainsSingularEssence q x →
        F.N.AdequateIdea q ∧
        F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.AdequateCause h (F.N.ideaMode q) := by
  obtain ⟨g,a,seed,hg,ag,known,root,seen,adequate⟩ :=
    F.V31DivineSeed J R h b self episode human actual direct selfEternal bodyEternal
  exact ⟨g,a,seed,hg,ag,adequate,root,known,fun q x step target =>
    F.V31ThroughAttributeSeed J R h b g x episode seed q a human actual hg direct seen adequate
      known bodyEternal root step target⟩

/-- Affective interpretation of properly located intuitive knowledge.
The coincidence of intellectual fulfilment, self-understanding and
the recognition of an eternal cause is an additional bridge;
adequacy alone does not imply joy. -/
structure IntuitiveJoyLaws (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J) where
  love : IntellectualLove F.N
  fulfilment :
    ∀ h g a seed q x, R.attributeEssence g a seed → F.derivation.followsInMind [seed] q h →
      R.explainsSingularEssence q x → F.N.AdequateIdea q →
      F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.AdequateCause h (F.N.ideaMode q) →
      love.contemplatesSelf h q ∧ love.fulfillmentByUnderstanding h q
  graspsEternalCause :
    ∀ h g episode q, F.G.knowsGodThrough h g episode →
      love.contemplatesSelf h q → love.seesCauseAsEternal h g q
  notPresentImageAlone :
    ∀ h g q, love.seesCauseAsEternal h g q → love.notSolelyImaginedAsPresent h q

/-- Use one fixed seed and one actual derivation throughout joy and love. -/
theorem V32JoyAt (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (h g x : F.M.Thing)
    (episode seed q : F.M.Idea) (a : F.M.Attribute)
    (root : R.attributeEssence g a seed)
    (derivation : F.derivation.followsInMind [seed] q h)
    (essence : R.explainsSingularEssence q x) (clear : F.N.AdequateIdea q)
    (formal : F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.AdequateCause h (F.N.ideaMode q))
    (known : F.G.knowsGodThrough h g episode) :
    L.love.contemplatesSelf h q ∧ L.love.fulfillmentByUnderstanding h q ∧
      L.love.seesCauseAsEternal h g q := by
  obtain ⟨self,fulfils⟩ := L.fulfilment h g a seed q x root derivation essence clear formal
  exact ⟨self,fulfils,L.graspsEternalCause h g episode q known self⟩

theorem V32cLoveFromJoy (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (h g : F.M.Thing) (q : F.M.Idea)
    (fulfilled : L.love.fulfillmentByUnderstanding h q)
    (eternalCause : L.love.seesCauseAsEternal h g q) :
    IntellectuallyLoves L.love h g q :=
  ⟨fulfilled,eternalCause,L.notPresentImageAlone h g q eternalCause⟩

theorem V32 (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (h b : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    ∃ g a seed, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
      ∀ q x, F.derivation.followsInMind [seed] q h → R.explainsSingularEssence q x →
        L.love.contemplatesSelf h q ∧ L.love.fulfillmentByUnderstanding h q ∧
          L.love.seesCauseAsEternal h g q := by
  obtain ⟨g,a,seed,hg,_,adequate,root,known,route⟩ :=
    F.V31 J R h b self episode human actual direct selfEternal bodyEternal
  refine ⟨g,a,seed,hg,adequate,root,?_⟩
  intro q x derivation essence
  obtain ⟨clear,formal⟩ := route q x derivation essence
  exact F.V32JoyAt J R L h g x episode seed q a root derivation essence clear formal known

theorem V32c (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (h b : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    ∃ g a seed, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
      ∀ q x, F.derivation.followsInMind [seed] q h → R.explainsSingularEssence q x →
        L.love.contemplatesSelf h q ∧ IntellectuallyLoves L.love h g q := by
  obtain ⟨g,a,seed,hg,adequate,root,route⟩ :=
    F.V32 J R L h b self episode human actual direct selfEternal bodyEternal
  refine ⟨g,a,seed,hg,adequate,root,?_⟩
  intro q x derivation essence
  obtain ⟨sees,fulfils,eternalCause⟩ := route q x derivation essence
  exact ⟨sees,F.V32cLoveFromJoy J R L h g q fulfils eternalCause⟩

end ThroughVEternalKnowledge
end EthicaClosed
#print axioms EthicaClosed.ThroughVEternalKnowledge.V31DivineSeed
#print axioms EthicaClosed.ThroughVEternalKnowledge.V31ThroughAttributeSeed
#print axioms EthicaClosed.ThroughVEternalKnowledge.V31
#print axioms EthicaClosed.ThroughVEternalKnowledge.V32
#print axioms EthicaClosed.ThroughVEternalKnowledge.V32c
