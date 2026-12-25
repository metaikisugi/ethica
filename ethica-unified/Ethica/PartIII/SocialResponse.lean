import Ethica.PartIII.TemporalAffect

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}
variable (V : PreservationImages D)

structure SocialBridges where
  imaginesBenefit : M.Thing → M.Thing → M.Thing → Nat → M.Time → Prop
  imaginesHarm : M.Thing → M.Thing → M.Thing → Nat → M.Time → Prop
  imaginedCause : M.Thing → M.Thing → M.Thing → M.Thing → M.Time → Prop
  b21BenefitCountsAsPreserving : ∀ h e x n t, imaginesBenefit h e x n t → V.picturesPreserved h e x t
  b21HarmCountsAsDestructive : ∀ h e x n t, imaginesHarm h e x n t → V.picturesDestroyed h e x t
  b23PreservingImpedesExclusion :
    ∀ h e x t, V.favorsExclusion h e t → V.picturesPreserved h e x t → V.impedes h x t
  b22ImaginedCauseTransfersAttribution :
    ∀ h e z x t, imaginedCause h e z x t → E.attributesExternally h z x t
  b21PositiveResponseIncreases :
    ∀ h e x y m n t, D.Loves h e t → m < n → imaginesBenefit h e x m t → imaginesBenefit h e y n t →
      D.signedContribution h x t < D.signedContribution h y t
  b21NegativeResponseDeepens :
    ∀ h e x y m n t, D.Loves h e t → m < n → imaginesHarm h e x m t → imaginesHarm h e y n t →
      D.signedContribution h y t < D.signedContribution h x t
  b23PositiveResponseIncreases :
    ∀ h e x y m n t, D.Hates h e t → m < n → imaginesHarm h e x m t → imaginesHarm h e y n t →
      D.signedContribution h x t < D.signedContribution h y t
  b23NegativeResponseDeepens :
    ∀ h e x y m n t, D.Hates h e t → m < n → imaginesBenefit h e x m t → imaginesBenefit h e y n t →
      D.signedContribution h y t < D.signedContribution h x t

namespace SocialBridges
variable (B : SocialBridges V)

theorem III21 (h e x : M.Thing) (n : Nat) (t : M.Time) (love : D.Loves h e t) :
    (B.imaginesBenefit h e x n t → D.Benefit h x t) ∧
    (B.imaginesHarm h e x n t → D.Harm h x t) :=
  ⟨fun i => (V.III19 h e x t love).2 (B.b21BenefitCountsAsPreserving h e x n t i),
   fun i => (V.III19 h e x t love).1 (B.b21HarmCountsAsDestructive h e x n t i)⟩

theorem III21Magnitude (h e x y : M.Thing) (m n : Nat) (t : M.Time)
    (love : D.Loves h e t) (greater : m < n) :
    (B.imaginesBenefit h e x m t → B.imaginesBenefit h e y n t →
      D.Benefit h x t ∧ D.Benefit h y t ∧ D.signedContribution h x t < D.signedContribution h y t) ∧
    (B.imaginesHarm h e x m t → B.imaginesHarm h e y n t →
      D.Harm h x t ∧ D.Harm h y t ∧ D.signedContribution h y t < D.signedContribution h x t) :=
  ⟨fun i j => ⟨(III21 V B h e x m t love).1 i,(III21 V B h e y n t love).1 j,
    B.b21PositiveResponseIncreases h e x y m n t love greater i j⟩,
   fun i j => ⟨(III21 V B h e x m t love).2 i,(III21 V B h e y n t love).2 j,
    B.b21NegativeResponseDeepens h e x y m n t love greater i j⟩⟩

theorem affectWithAttributedCause (h e z x : M.Thing) (t : M.Time)
    (cause : B.imaginedCause h e z x t) :
    (D.Benefit h x t → D.Loves h z t) ∧ (D.Harm h x t → D.Hates h z t) :=
  let attributed := B.b22ImaginedCauseTransfersAttribution h e z x t cause
  ⟨fun a => ⟨x,a,attributed⟩,fun a => ⟨x,a,attributed⟩⟩

theorem III22 (h e z x : M.Thing) (n : Nat) (t : M.Time)
    (love : D.Loves h e t) (cause : B.imaginedCause h e z x t) :
    (B.imaginesBenefit h e x n t → D.Loves h z t) ∧
    (B.imaginesHarm h e x n t → D.Hates h z t) :=
  ⟨fun i => (affectWithAttributedCause V B h e z x t cause).1 ((III21 V B h e x n t love).1 i),
   fun i => (affectWithAttributedCause V B h e z x t cause).2 ((III21 V B h e x n t love).2 i)⟩

theorem III23 (h e x : M.Thing) (n : Nat) (t : M.Time) (hate : D.Hates h e t) :
    (B.imaginesHarm h e x n t → D.Benefit h x t) ∧
    (B.imaginesBenefit h e x n t → D.Harm h x t) :=
  ⟨fun i => V.III20 h e x t hate (B.b21HarmCountsAsDestructive h e x n t i),
   fun i => V.impedingImageIsNegative h x t (B.b23PreservingImpedesExclusion h e x t
       (V.b20HatedImageIsExcluded h e t hate) (B.b21BenefitCountsAsPreserving h e x n t i))⟩

theorem III23Magnitude (h e x y : M.Thing) (m n : Nat) (t : M.Time)
    (hate : D.Hates h e t) (greater : m < n) :
    (B.imaginesHarm h e x m t → B.imaginesHarm h e y n t →
      D.Benefit h x t ∧ D.Benefit h y t ∧ D.signedContribution h x t < D.signedContribution h y t) ∧
    (B.imaginesBenefit h e x m t → B.imaginesBenefit h e y n t →
      D.Harm h x t ∧ D.Harm h y t ∧ D.signedContribution h y t < D.signedContribution h x t) :=
  ⟨fun i j => ⟨(III23 V B h e x m t hate).1 i,(III23 V B h e y n t hate).1 j,
    B.b23PositiveResponseIncreases h e x y m n t hate greater i j⟩,
   fun i j => ⟨(III23 V B h e x m t hate).2 i,(III23 V B h e y n t hate).2 j,
    B.b23NegativeResponseDeepens h e x y m n t hate greater i j⟩⟩
theorem III24 (h e z x : M.Thing) (n : Nat) (t : M.Time)
    (hate : D.Hates h e t) (cause : B.imaginedCause h e z x t) :
    (B.imaginesBenefit h e x n t → D.Hates h z t) ∧
    (B.imaginesHarm h e x n t → D.Loves h z t) :=
  ⟨fun i => (affectWithAttributedCause V B h e z x t cause).2 ((III23 V B h e x n t hate).2 i),
   fun i => (affectWithAttributedCause V B h e z x t cause).1 ((III23 V B h e x n t hate).1 i)⟩
end SocialBridges

/-- Two responses with the correct sign can be ordered the wrong way. -/
theorem correctValenceDoesNotForceMagnitudeOrder :
    ∃ stimulus : Bool → Nat, ∃ response : Bool → Int,
      stimulus false < stimulus true ∧ (∀ i, 0 < response i) ∧ response true < response false :=
  ⟨fun i => if i then 2 else 1, fun i => if i then 1 else 2,
    by decide, fun i => by cases i <;> decide, by decide⟩

end EthicaPartIII
#print axioms EthicaPartIII.SocialBridges.III21
#print axioms EthicaPartIII.SocialBridges.III22
#print axioms EthicaPartIII.SocialBridges.III23
#print axioms EthicaPartIII.SocialBridges.III24
