import Ethica.Closed.SharedUsefulness
import Ethica.Closed.AttributionAndVariation

namespace EthicaClosed.ThroughIVAgency
variable (F : ThroughIVAgency) (A : EthicaPartIV.Agreement F.V.evaluation F.V.effort)

structure PassiveAgreementLaws where
  agreementIsAtThisEffect : F.M.Thing → F.M.Thing → F.M.Operation → F.M.Thing → Prop
  positiveGroundOfAgreedEffect :
    ∀ h x o e, agreementIsAtThisEffect h x o e → A.agrees h x o →
      F.V.effort.effectOfPersistence h e
  thisPositiveGroundIsActive :
    ∀ h x o e, agreementIsAtThisEffect h x o e →
      F.V.effort.effectOfActualEssence h e → F.V.core.affect.Acts h e

/-- The exact effect cannot be both a passion and a positive
preservative ground under the stated activation rule. No global
Agreement record is needed for this local obstruction. -/
theorem IV32NoPositiveGroundAtPassiveEffect (h e : F.M.Thing)
    (finite : F.M.FiniteDeterminate h)
    (activation : F.V.effort.effectOfActualEssence h e → F.V.core.affect.Acts h e)
    (passive : F.V.core.affect.Suffers h e) :
    ¬ F.V.effort.effectOfPersistence h e := by
  intro persists
  have essence := ((F.V.core.III07 h finite).1 e).mpr persists
  exact F.V.core.affect.actionAndPassionCannotBeSameEffectInSameScope h e
    (activation essence) passive

theorem IV32 (B : PassiveAgreementLaws F A) (h x e : F.M.Thing)
    (o : F.M.Operation) (finite : F.M.FiniteDeterminate h)
    (atEffect : B.agreementIsAtThisEffect h x o e) (passive : F.V.core.affect.Suffers h e) :
    ¬ A.agrees h x o := by
  intro agreement
  exact F.IV32NoPositiveGroundAtPassiveEffect h e finite
    (B.thisPositiveGroundIsActive h x o e atEffect) passive
    (B.positiveGroundOfAgreedEffect h x o e atEffect agreement)

/-- A distal route and a reported direction are separate. The
latter is explicitly attributed to this person's dated encounter,
idea and effect, not to any effect that happens to be passive. -/
structure LocatedPassiveEpisode
    (reaches : F.M.Thing → F.M.Thing → F.M.Operation → Prop)
    (attributed : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Operation →
      F.M.Time → F.M.Idea → F.M.Thing → ThroughIIIEmbodied.Direction → Prop)
    (h x b : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (i : F.M.Idea) (e : F.M.Thing) (d : ThroughIIIEmbodied.Direction) : Prop where
  own : F.N.directMindObject h b
  bodilyRoute : reaches x b o
  represents : F.N.occurrenceRepresentedBy i b o
  sees : F.N.perceivesOccurrenceIdea h i
  source : F.agency.causedThroughIdea h i e
  incomplete : ¬ F.N.AdequateIdea i
  datedAttribution : attributed h x b o t i e d

theorem IV33SuffersAtLocatedEpisode
    {reaches : F.M.Thing → F.M.Thing → F.M.Operation → Prop}
    {attributed : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Operation →
      F.M.Time → F.M.Idea → F.M.Thing → ThroughIIIEmbodied.Direction → Prop}
    {h x b : F.M.Thing} {o : F.M.Operation} {t : F.M.Time}
    {i : F.M.Idea} {e : F.M.Thing} {d : ThroughIIIEmbodied.Direction}
    (human : F.N.human h) (actual : F.M.Exists h)
    (episode : F.LocatedPassiveEpisode reaches attributed h x b o t i e d) :
    F.V.core.affect.Suffers h e :=
  ((F.asAgency.III01 h i human actual episode.sees).2 e episode.source).2 episode.incomplete

/-- At a common stimulus, comparison is only across the specified
effects. Different recorded directions distinguish these scoped
profiles, not the complete essence of either person. -/
theorem IV33FromLocatedPassions
    {reaches : F.M.Thing → F.M.Thing → F.M.Operation → Prop}
    {attributed : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Operation →
      F.M.Time → F.M.Idea → F.M.Thing → ThroughIIIEmbodied.Direction → Prop}
    (h k x b c l : F.M.Thing) (o p r : F.M.Operation) (t u : F.M.Time)
    (i j q : F.M.Idea) (e f s : F.M.Thing) (d v w : ThroughIIIEmbodied.Direction)
    (humanH : F.N.human h) (actualH : F.M.Exists h)
    (humanK : F.N.human k) (actualK : F.M.Exists k)
    (differentPeople : h ≠ k) (differentTimes : t ≠ u)
    (first : F.LocatedPassiveEpisode reaches attributed h x b o t i e d)
    (second : F.LocatedPassiveEpisode reaches attributed k x c p t j f v)
    (later : F.LocatedPassiveEpisode reaches attributed h x l r u q s w)
    (cross : d ≠ v) (within : d ≠ w) :
    (h ≠ k ∧ F.V.core.affect.Suffers h e ∧ F.V.core.affect.Suffers k f ∧ d ≠ v) ∧
    (t ≠ u ∧ F.V.core.affect.Suffers h e ∧ F.V.core.affect.Suffers h s ∧ d ≠ w) := by
  have phase := F.IV33SuffersAtLocatedEpisode humanH actualH first
  exact ⟨⟨differentPeople,phase,F.IV33SuffersAtLocatedEpisode humanK actualK second,cross⟩,
    ⟨differentTimes,phase,F.IV33SuffersAtLocatedEpisode humanH actualH later,within⟩⟩


end EthicaClosed.ThroughIVAgency

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (T : StateSensitiveAffect F A)

structure PassiveVariationLaws where
  realizesThisInfluence : F.M.Thing → F.M.Idea → F.M.Time → Direction → F.M.Thing → Prop
  natureDiffersInResponse : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  natureVariesTowardTarget : F.M.Thing → F.M.Thing → F.M.Time → F.M.Time → Prop
  crossResponsesGiveDifferentRespects :
    ∀ h k e t i j v w p q, A.imagination.presentsAsHere h e i t → A.imagination.presentsAsHere k e j t →
      realizesThisInfluence h i t v p → realizesThisInfluence k j t w q →
      F.affect.Suffers h p → F.affect.Suffers k q → v ≠ w →
      natureDiffersInResponse h k e t
  changingResponseGivesVariation :
    ∀ h e t u i j v w p q, A.imagination.presentsAsHere h e i t → A.imagination.presentsAsHere h e j u →
      realizesThisInfluence h i t v p → realizesThisInfluence h j u w q →
      F.affect.Suffers h p → F.affect.Suffers h q → v ≠ w →
      natureVariesTowardTarget h e t u

theorem IV33 (L : PassiveVariationLaws F A) (h k g e : F.M.Thing) (t u : F.M.Time)
    (humanH : F.N.human h) (actualH : F.M.Exists h)
    (humanK : F.N.human k) (actualK : F.M.Exists k) (god : F.M.God g) (external : F.N.Body e)
    (individuals : h ≠ k) (times : t ≠ u)
    (a : BodilyEncounter F A h e t) (b : BodilyEncounter F A k e t)
    (later : BodilyEncounter F A h e u)
    (cross : T.bodilyContrast a.body a.operation t b.body b.operation t)
    (within : T.bodilyContrast a.body a.operation t later.body later.operation u)
    (p q r : F.M.Thing) (passP : F.affect.Suffers h p) (passQ : F.affect.Suffers k q)
    (passR : F.affect.Suffers h r)
    (locatedP : ∀ i v, A.imagination.presentsAsHere h e i t → T.influenceKind i h t v → L.realizesThisInfluence h i t v p)
    (locatedQ : ∀ i v, A.imagination.presentsAsHere k e i t → T.influenceKind i k t v → L.realizesThisInfluence k i t v q)
    (locatedR : ∀ i v, A.imagination.presentsAsHere h e i u → T.influenceKind i h u v → L.realizesThisInfluence h i u v r) :
    L.natureDiffersInResponse h k e t ∧ L.natureVariesTowardTarget h e t u := by
  obtain ⟨⟨_,i,j,v,w,hereI,hereJ,kindI,kindJ,diff⟩,
      ⟨_,first,second,kv,kw,hereFirst,hereSecond,kindFirst,kindSecond,change⟩⟩ :=
    F.III51Both A T h k g e t u humanH actualH humanK actualK god external individuals times a b later cross within
  exact ⟨L.crossResponsesGiveDifferentRespects h k e t i j v w p q hereI hereJ
      (locatedP i v hereI kindI) (locatedQ j w hereJ kindJ) passP passQ diff,
    L.changingResponseGivesVariation h e t u first second kv kw p r hereFirst hereSecond
      (locatedP first kv hereFirst kindFirst) (locatedR second kw hereSecond kindSecond) passP passR change⟩

end EthicaClosed.ThroughIIIEmbodied

#print axioms EthicaClosed.ThroughIVAgency.IV32NoPositiveGroundAtPassiveEffect

#print axioms EthicaClosed.ThroughIVAgency.IV33FromLocatedPassions
