import Ethica.Closed.V23AttributeTransferAudit
import Ethica.Closed.ScopedDivineEncounter

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable {F : ThroughIIConstitution} {Q : EssenceInvolvementBridges F.N}
  {C : F.ScopedEncounterContent}

/-- The extraction field promises one adequate carrier, not that
every carrier of that content is adequate. Widening the labels of
other ideas therefore does not change the extraction law. -/
def ScopedDivineFeatureLaws.allowAdditionalRepresentations
    (D : F.ScopedDivineFeatureLaws Q C) (R : F.M.Idea → F.M.Thing → Prop) :
    F.ScopedDivineFeatureLaws Q.existenceIndexed C where
  common := D.common
  divineFeature := D.divineFeature
  reflectsFeature i a := D.reflectsFeature i a ∨ R i a
  carriesFeature := D.carriesFeature
  commonAtBothScales g i involves := D.commonAtBothScales g i involves.1
  markFromContent := D.markFromContent
  actualEncounter := D.actualEncounter
  featureExtraction h i a seen mark := by
    obtain ⟨k,rep,access,marks⟩ := D.featureExtraction h i a seen mark
    exact ⟨k,.inl rep,access,marks⟩

end EthicaClosed.ThroughIIConstitution
