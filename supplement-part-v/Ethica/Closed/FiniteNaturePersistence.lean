import Ethica.Closed.FiniteNatureConstitution
import Ethica.Closed.ScopedAgency

namespace EthicaClosed
open EthicaPartII EthicaPartIII

variable (F : ThroughIIIPersistence)
abbrev ThroughIIIPersistence.Model (F : ThroughIIIPersistence) := F.toThroughII.M

set_option maxHeartbeats 3000000 in
/-- Widening the effect of the finite nature leaves the vocabulary of
bodily variation fixed. The conatus profiles must, however, grow with
the widened effect relation if the two readings of III.7 are to agree. -/
def ThroughIIIPersistence.withMoreFiniteNature
    (R : F.Model.Thing → F.Model.Thing → Prop) : ThroughIIIPersistence where
  toThroughII := F.toThroughII.withMoreFiniteNature R
  affect :=
    { causallyContributes := F.affect.causallyContributes
      clearFromCauseAlone := F.affect.clearFromCauseAlone
      effectIn := F.affect.effectIn
      isBodilyModificationOf := F.affect.isBodilyModificationOf
      ideaOfModification := F.affect.ideaOfModification
      capacityAt := F.affect.capacityAt
      supportsExercise := F.affect.supportsExercise
      impedesExercise := F.affect.impedesExercise
      bodilyChangeBetween := F.affect.bodilyChangeBetween
      preservesTrace := F.affect.preservesTrace
      preservesImage := F.affect.preservesImage }
  conatus :=
    { remainsWithin := F.conatus.remainsWithin
      destroys := F.conatus.destroys
      definitionAffirmsNature := F.conatus.definitionAffirmsNature
      cooccursInBearer := F.conatus.cooccursInBearer
      opposes := F.conatus.opposes
      tendsToPersist := F.conatus.tendsToPersist
      effectOfActualEssence := fun x y => F.conatus.effectOfActualEssence x y ∨ R x y
      effectOfPersistence := fun x y => F.conatus.effectOfPersistence x y ∨ R x y }
  conatusLaws :=
    { b04DefinitionAffirms := F.conatusLaws.b04DefinitionAffirms
      b04AffirmationPrecludesInternalDestruction := F.conatusLaws.b04AffirmationPrecludesInternalDestruction
      b05CooccurringDestroyerWouldDestroyFromWithin :=
        F.conatusLaws.b05CooccurringDestroyerWouldDestroyFromWithin
      b06RepelsWhatWouldDestroy := F.conatusLaws.b06RepelsWhatWouldDestroy
      b06PowerInOppositionManifestsPersistence := F.conatusLaws.b06PowerInOppositionManifestsPersistence
      b07ActualEssenceIdentifiesEffectsOfThisNature := by
        intro x y actual
        have keep := F.conatusLaws.b07ActualEssenceIdentifiesEffectsOfThisNature x y actual
        constructor
        · rintro (old | added)
          · exact (keep.mp old).elim Or.inl (fun e => .inr (.inl e))
          · exact .inr (.inr added)
        · rintro (infinite | finite | added)
          · exact .inl (keep.mpr (.inl infinite))
          · exact .inl (keep.mpr (.inr finite))
          · exact .inr added
      b07PowerWithThisDeterminateNatureHasSameEffect := by
        intro x y actual effort invariant
        have keep := F.conatusLaws.b07PowerWithThisDeterminateNatureHasSameEffect x y actual effort invariant
        constructor
        · rintro (infinite | finite | added)
          · exact .inl (keep.mp (.inl infinite))
          · exact .inl (keep.mp (.inr finite))
          · exact .inr added
        · rintro (old | added)
          · exact (keep.mpr old).elim Or.inl (fun e => .inr (.inl e))
          · exact .inr (.inr added) }
  duration :=
    { intrinsicTerminationAt := F.duration.intrinsicTerminationAt
      destructionByTime := F.duration.destructionByTime
      b08FixedIntrinsicEndRequiresInternalDestroyer := F.duration.b08FixedIntrinsicEndRequiresInternalDestroyer
      b08AbsentLaterNeedsDestruction := F.duration.b08AbsentLaterNeedsDestruction }

/-- Keeping the old essence profile while changing its intended
nature relation fails for any actual subject with a genuinely new consequence. -/
theorem ThroughIIIPersistence.oldEssenceProfileFailsWithNewEffect
    (R : F.Model.Thing → F.Model.Thing → Prop) (x y : F.Model.Thing)
    (actual : F.Model.Exists x) (added : R x y) (absent : ¬ F.Model.EffectFollowsFromNature x y) :
    ¬ (F.conatus.effectOfActualEssence x y ↔
       (F.Model.withMoreFiniteNature R).EffectFollowsFromNature x y) :=
  fun kept => absent ((F.conatusLaws.b07ActualEssenceIdentifiesEffectsOfThisNature x y actual).mp
    (kept.mpr (.inr (.inr added))))

end EthicaClosed
#print axioms EthicaClosed.ThroughIIIPersistence.withMoreFiniteNature
#print axioms EthicaClosed.ThroughIIIPersistence.oldEssenceProfileFailsWithNewEffect
