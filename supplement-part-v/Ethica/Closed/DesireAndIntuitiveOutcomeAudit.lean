import Ethica.Closed.IntuitiveKindAudit
import Ethica.Closed.CausalUnderstandingOfAffects

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable {F : ThroughIIConstitution} {K : KnowledgeRoutes F.N} {D : DerivationBridges F.N}

/-- A retained rational desire need not have produced an intuitive
result. The current V.28 bridge has a constructive implication
only when a third-kind conclusion has independently been supplied. -/
def DesireForIntuitiveDerivation.withoutIntuitiveOutcomes
    (B : F.DesireForIntuitiveDerivation K D) :
    F.DesireForIntuitiveDerivation K.withoutThird D where
  desiresThrough := B.desiresThrough
  producesIntuitiveUnderstandingFrom _ _ _ := False
  productiveIntuitiveDesireNeedsAdequateSource := B.productiveIntuitiveDesireNeedsAdequateSource
  carriedThroughThisSecondKindPremise _ _ _ _ _ _ _ third _ _ := False.elim third
  realizesDesireForThisKnowledge _ _ _ impossible := False.elim impossible

end EthicaClosed.ThroughIIConstitution
