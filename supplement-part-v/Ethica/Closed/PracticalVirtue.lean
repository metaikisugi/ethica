import Ethica.Closed.Persistence
import Ethica.PartIV.Virtue

namespace EthicaClosed

/-- A single extension of the III.4–8 package. The proof of each
local claim reuses the same conatus and same interpretation of
the effect of an essence. These fields are not given afresh for
each proposition. -/
structure ThroughIVVirtue extends ThroughIIIPersistence where
  evaluation : EthicaPartIV.Vocabulary toThroughIIIPersistence.affect
  practical : EthicaPartIV.PracticalEssence evaluation toThroughIIIPersistence.conatus
  practicalLaws : EthicaPartIV.PracticalBridges evaluation toThroughIIIPersistence.conatus practical

namespace ThroughIVVirtue

variable (F : ThroughIVVirtue)
open EthicaPartIII.ConatusVocabulary

theorem IV20 (x k : F.toThroughIIIPersistence.toThroughII.I.val.val.Thing)
    (finite : F.toThroughIIIPersistence.toThroughII.I.val.val.FiniteDeterminate x) :
    F.toThroughIIIPersistence.conatus.SameOperativeProfile x ∧
    (F.practical.preservativeCapacity x < F.practical.preservativeCapacity k →
      F.practical.virtueDegree x < F.practical.virtueDegree k) ∧
    (F.practical.neglectsPreservation x → F.practical.impotentInPreservation x) :=
  ⟨(F.toThroughIIIPersistence.III07 x finite).1,
    F.practicalLaws.b20VirtueOrderPreservesCapacityOrder x k,
    F.practicalLaws.b20NeglectShowsImpotence x⟩

theorem IV21 (x : F.toThroughIIIPersistence.toThroughII.I.val.val.Thing)
    (finite : F.toThroughIIIPersistence.toThroughII.I.val.val.FiniteDeterminate x) :
    F.practical.desiresLivingWell x → F.practical.desiresActualLife x := by
  intro desired
  obtain ⟨e,essence⟩ := F.practicalLaws.b21DesiringWellExpressesActualEssence x desired
  have same := (F.toThroughIIIPersistence.III07 x finite).1
  exact F.practicalLaws.b21SameEndInPersistentEffort x e desired ((same e).mp essence)

theorem IV22 (x e p : F.toThroughIIIPersistence.toThroughII.I.val.val.Thing)
    (finite : F.toThroughIIIPersistence.toThroughII.I.val.val.FiniteDeterminate x)
    (virtue : F.evaluation.VirtuousPower x e)
    (persistence : F.toThroughIIIPersistence.conatus.effectOfPersistence x p) :
    ¬ F.practical.priorInConception x e p := by
  intro earlier
  have same := (F.toThroughIIIPersistence.III07 x finite).1
  have persists := (same e).mp (F.practicalLaws.b22VirtueUsesThisEssence x e virtue)
  exact F.practicalLaws.b22EssenceCannotPrecedeItself x e
    (F.practicalLaws.b22PriorityWouldTransferToSameEssence x e p persists persistence earlier)

theorem IV22c (x e p : F.toThroughIIIPersistence.toThroughII.I.val.val.Thing)
    (finite : F.toThroughIIIPersistence.toThroughII.I.val.val.FiniteDeterminate x)
    (virtue : F.evaluation.VirtuousPower x e)
    (persistence : F.toThroughIIIPersistence.conatus.effectOfPersistence x p) :
    ¬ F.practical.priorInConception x e p ∧ F.practical.properUtilityBasis x e :=
  ⟨F.IV22 x e p finite virtue persistence,
    F.practicalLaws.b22cLivingDesireSuppliesUtilityBasis x e virtue
      (F.IV21 x finite (F.practicalLaws.b22cVirtueIsAnInstanceOfLivingWell x e virtue))⟩

end ThroughIVVirtue
end EthicaClosed
#print axioms EthicaClosed.ThroughIVVirtue.IV20
#print axioms EthicaClosed.ThroughIVVirtue.IV21
#print axioms EthicaClosed.ThroughIVVirtue.IV22
#print axioms EthicaClosed.ThroughIVVirtue.IV22c
