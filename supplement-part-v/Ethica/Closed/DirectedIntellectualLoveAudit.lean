import Ethica.Closed.DivineInclusionAndRestrictedLoveAudit

namespace EthicaPartV.IntellectualLove
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}

/-- The least directed relation validated by the V.36c rule is
the projection of its restricted-activity relation. -/
def restrictedProjection (L : IntellectualLove N) (g h : M.Thing) (i : M.Idea) : Prop :=
  ∃ j, L.representsRestrictedActivity h g i j

theorem V36cClosureIffContainsRestrictedProjection (L : IntellectualLove N) :
    (∀ h g i j, L.representsRestrictedActivity h g i j → L.directedToHumanQua g h i) ↔
    (∀ g h i, L.restrictedProjection g h i → L.directedToHumanQua g h i) := by
  exact ⟨fun entails g h i ⟨j,activity⟩ => entails h g i j activity,
    fun contains h g i j activity => contains g h i ⟨j,activity⟩⟩

end EthicaPartV.IntellectualLove

namespace EthicaClosed.ThroughVEternalKnowledge
open EthicaPartV
variable {F : ThroughVEternalKnowledge} {J : F.DivineFeatureContext}
  {R : F.IntuitiveCausalLaws J}

def IntuitiveJoyLaws.withDirectedReading (L : F.IntuitiveJoyLaws J R)
    (direct : F.M.Thing → F.M.Thing → F.M.Idea → Prop) : F.IntuitiveJoyLaws J R where
  love := { L.love with directedToHumanQua := direct }
  fulfilment := L.fulfilment
  graspsEternalCause := L.graspsEternalCause
  notPresentImageAlone := L.notPresentImageAlone

/-- Neither the finite nor the divine love proof used by V.36
consumes the later directed reading. -/
def LoveAspectLaws.withDirectedReading {L : F.IntuitiveJoyLaws J R}
    (S : F.LoveAspectLaws J R L) (direct : F.M.Thing → F.M.Thing → F.M.Idea → Prop) :
    F.LoveAspectLaws J R (L.withDirectedReading direct) where
  derivationHasEternalGround := S.derivationHasEternalGround
  loveInheritsEternalGround := S.loveInheritsEternalGround
  unlimitedPerfection := S.unlimitedPerfection
  divineSelfConception := S.divineSelfConception
  fulfilmentOfDivineSelfConception := S.fulfilmentOfDivineSelfConception
  restrictedSelfConception := S.restrictedSelfConception
end EthicaClosed.ThroughVEternalKnowledge

#print axioms EthicaPartV.IntellectualLove.V36cClosureIffContainsRestrictedProjection
