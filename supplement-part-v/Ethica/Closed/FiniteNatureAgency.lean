import Ethica.Closed.FiniteNaturePersistence

namespace EthicaClosed

set_option maxHeartbeats 3000000 in
/-- Extensions supported away from formal idea modes leave the tracing
relation of III.1 unchanged. Adequacy, perception, and bodily variation
are not defined by the extra effect edges. -/
def ThroughIIIAgency.withMoreFiniteNature (F : ThroughIIIAgency)
    (R : F.M.Thing → F.M.Thing → Prop)
    (notFromIdea : ∀ i e, ¬ R (F.N.ideaMode i) e) : ThroughIIIAgency where
  toThroughIIIPersistence := F.layer.withMoreFiniteNature R
  individuals :=
    { b10SubstantialNecessitySurvivesIntrinsicRestriction := F.individuals.b10SubstantialNecessitySurvivesIntrinsicRestriction
      b10cActualHumanHasEssenceRepresentative := F.individuals.b10cActualHumanHasEssenceRepresentative }
  constitution :=
    { b11PriorIdeasConstituteActualMind := F.constitution.b11PriorIdeasConstituteActualMind
      b11ActualPrimaryIdeaHasExistenceIdeatum := F.constitution.b11ActualPrimaryIdeaHasExistenceIdeatum
      b11NonsingularActualObjectNeedsAttributeRoute := F.constitution.b11NonsingularActualObjectNeedsAttributeRoute
      b11PrimaryStableInfiniteObjectSupportsIntrinsicHumanExistence := F.constitution.b11PrimaryStableInfiniteObjectSupportsIntrinsicHumanExistence }
  mentalPart :=
    { b11cPrimaryFiniteIdeaMakesMindPart := F.mentalPart.b11cPrimaryFiniteIdeaMakesMindPart
      b11cQuaMindSupportsPerception := F.mentalPart.b11cQuaMindSupportsPerception
      b12SameObjectPredecessorFixesMindQualification := F.mentalPart.b12SameObjectPredecessorFixesMindQualification }
  agency :=
    { mentalRealization := F.agency.mentalRealization
      adequateScope := F.agency.adequateScope
      widenedScope := F.agency.widenedScope
      perceptIsActual := F.agency.perceptIsActual
      realizeFormalEffect := by
        intro h i f qua edge
        apply F.agency.realizeFormalEffect h i f qua
        rcases edge with divine | finite | new_
        · exact .inl divine
        · exact .inr finite
        · exact (notFromIdea i f new_).elim
      sufficientScope := F.agency.sufficientScope
      insufficientScope := F.agency.insufficientScope
      adequateRealization := by
        intro h i f e realized scope
        obtain ⟨edge,c,clear⟩ := F.agency.adequateRealization h i f e realized scope
        exact ⟨edge.elim Or.inl (fun e' => .inr (.inl e')),c,clear⟩
      partialRealization := by
        intro h i f e realized scope
        obtain ⟨edge,c,unclear⟩ := F.agency.partialRealization h i f e realized scope
        exact ⟨edge.elim Or.inl (fun old => .inr (old.elim Or.inl (fun e' => .inr (.inl e')))),c,unclear⟩ }

theorem ThroughIIIAgency.tracedEffectIffBeforeFiniteWidening (F : ThroughIIIAgency)
    (R : F.M.Thing → F.M.Thing → Prop)
    (notFromIdea : ∀ i e, ¬ R (F.N.ideaMode i) e)
    (h : F.M.Thing) (i : F.M.Idea) (e : F.M.Thing) :
    (F.withMoreFiniteNature R notFromIdea).agency.causedThroughIdea h i e ↔
      F.agency.causedThroughIdea h i e := by
  constructor
  · rintro ⟨f,divine | finite | additional,trace⟩
    · exact ⟨f,.inl divine,trace⟩
    · exact ⟨f,.inr finite,trace⟩
    · exact (notFromIdea i f additional).elim
  · rintro ⟨f,divine | finite,trace⟩
    · exact ⟨f,.inl divine,trace⟩
    · exact ⟨f,.inr (.inl finite),trace⟩

end EthicaClosed
#print axioms EthicaClosed.ThroughIIIAgency.withMoreFiniteNature
#print axioms EthicaClosed.ThroughIIIAgency.tracedEffectIffBeforeFiniteWidening
