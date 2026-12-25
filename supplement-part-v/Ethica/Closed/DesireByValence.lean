import Ethica.Closed.AssociatedAffects

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartIII

variable (F : ThroughIIIEmbodied) (A : EthicaClosed.ThroughIIConstitution.AffectionLayer F.C)
    (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)

structure DesireByValenceLaws where
  issuedFrom : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  sharesBasis : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  atMostForce : F.M.Thing → F.M.Time → F.M.Thing → F.M.Thing → Prop
  strictlyBelowForce : F.M.Thing → F.M.Time → F.M.Thing → F.M.Thing → Prop
  jointlySupported : F.M.Thing → F.M.Time → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  checkedBySadness : F.M.Thing → F.M.Time → F.M.Thing → F.M.Thing → Prop
  sharedDesireBasisExpressesEssence :
    ∀ h u v z x y t, issuedFrom h u x t → issuedFrom h v y t → sharesBasis h u v z t →
      F.conatus.effectOfActualEssence h z
  joyfulContributionStrictlySupports :
    ∀ h u x c z t, issuedFrom h u x t → F.Felt A E D h x t .joy →
      E.efficientSource c x → c ≠ h → F.conatus.effectOfPersistence h z →
      jointlySupported h t u c z ∧ strictlyBelowForce h t z u
  sadnessLimitsTheComparedDesire :
    ∀ h v y z t, issuedFrom h v y t → F.Felt A E D h y t .sadness →
      F.conatus.effectOfPersistence h z →
      checkedBySadness h t v y ∧ atMostForce h t v z
  weakThenStrictComparison :
    ∀ h t v z u, atMostForce h t v z → strictlyBelowForce h t z u → strictlyBelowForce h t v u

theorem IV18 (L : DesireByValenceLaws F A E D)
    (h u v z x y c : F.M.Thing) (t : F.M.Time) (finite : F.M.FiniteDeterminate h)
    (positive : L.issuedFrom h u x t) (negative : L.issuedFrom h v y t)
    (same : L.sharesBasis h u v z t) (joy : F.Felt A E D h x t .joy)
    (sad : F.Felt A E D h y t .sadness) (source : E.efficientSource c x) (external : c ≠ h) :
    F.conatus.effectOfPersistence h z ∧ L.jointlySupported h t u c z ∧
      L.checkedBySadness h t v y ∧ L.strictlyBelowForce h t v u := by
  have core := L.sharedDesireBasisExpressesEssence h u v z x y t positive negative same
  have preserves := ((F.persistence.III07 h finite).1 z).mp core
  obtain ⟨supports,above⟩ := L.joyfulContributionStrictlySupports h u x c z t positive joy source external preserves
  obtain ⟨limits,atMost⟩ := L.sadnessLimitsTheComparedDesire h v y z t negative sad preserves
  exact ⟨preserves,supports,limits,L.weakThenStrictComparison h t v z u atMost above⟩

end EthicaClosed.ThroughIIIEmbodied
