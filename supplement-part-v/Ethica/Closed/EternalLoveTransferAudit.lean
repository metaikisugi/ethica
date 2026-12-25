import Ethica.Closed.IntellectualJoyConcomitanceAudit

namespace EthicaClosed.ThroughVEternalKnowledge
open EthicaPartII EthicaPartV
variable {F : ThroughVEternalKnowledge} {J : F.DivineFeatureContext}
  {R : F.IntuitiveCausalLaws J}

/-- V.32's entire interface is independent of the eternal-aspect
classification used by V.33. -/
def IntuitiveJoyLaws.withEternalAspect (L : F.IntuitiveJoyLaws J R)
    (aspect : F.M.Idea → Prop) : F.IntuitiveJoyLaws J R where
  love := { L.love with eternalLoveAspect := aspect }
  fulfilment := L.fulfilment
  graspsEternalCause := L.graspsEternalCause
  notPresentImageAlone := L.notPresentImageAlone

/-- Every other V.33–36 field can be reused verbatim. Only transfer
from the eternal ground to the love's eternal aspect must be replaced. -/
def LoveAspectLaws.withEternalAspect {L : F.IntuitiveJoyLaws J R}
    (S : F.LoveAspectLaws J R L) (aspect : F.M.Idea → Prop)
    (inherits : ∀ h g q, L.love.hasEternalGround q → IntellectuallyLoves L.love h g q → aspect q) :
    F.LoveAspectLaws J R (L.withEternalAspect aspect) where
  derivationHasEternalGround := S.derivationHasEternalGround
  loveInheritsEternalGround := inherits
  unlimitedPerfection := S.unlimitedPerfection
  divineSelfConception := S.divineSelfConception
  fulfilmentOfDivineSelfConception := S.fulfilmentOfDivineSelfConception
  restrictedSelfConception := S.restrictedSelfConception

theorem erasedEternalAspectCannotKeepTheTransfer
    (L : F.IntuitiveJoyLaws J R) (h g : F.M.Thing) (q : F.M.Idea)
    (ground : L.love.hasEternalGround q) (loves : IntellectuallyLoves L.love h g q) :
    ¬ Nonempty (F.LoveAspectLaws J R (L.withEternalAspect (fun _ => False))) := by
  rintro ⟨S⟩
  exact S.loveInheritsEternalGround h g q ground loves
end EthicaClosed.ThroughVEternalKnowledge

#print axioms EthicaClosed.ThroughVEternalKnowledge.erasedEternalAspectCannotKeepTheTransfer
