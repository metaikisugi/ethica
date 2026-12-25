import Ethica.PartIII.Reciprocity

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W}
variable {J : ImaginationVocabulary Q} {E : AffectiveRecall J}
variable {D : AssociatedPower E} {V : PreservationImages D}
variable {R : AffectionContent W} {K : ImitationBridges D R}
variable {B : ConductBridges V}

structure PrideBridges (C : ReciprocityBridges B K) where
  representedLove : M.Thing → M.Thing → M.Time → Nat → Prop
  aidedEffort : M.Thing → M.Thing → M.Time → Nat → Nat → Prop
  selfJoy : M.Thing → M.Thing → M.Time → Nat → Nat → Prop
  gloryLevel : M.Thing → M.Thing → M.Time → Nat → Nat → Prop
  b34GreaterReceptionAidsEffort :
    ∀ h e t n, C.AimsAtReciprocity h e t → representedLove h e t n →
      ∃ a, aidedEffort h e t n a
  b34EffortOrder :
    ∀ h e t m n a b, m < n → representedLove h e t m → representedLove h e t n →
      aidedEffort h e t m a → aidedEffort h e t n b → a < b
  b34SelfConsideration :
    ∀ h e t m a, aidedEffort h e t m a → ∃ j, selfJoy h e t m j
  b34SelfJoyOrder :
    ∀ h e t m n a b j k, a < b → aidedEffort h e t m a → aidedEffort h e t n b →
      selfJoy h e t m j → selfJoy h e t n k → j < k
  b34NamesSelfJoyGlory : ∀ h e t m n, selfJoy h e t m n → gloryLevel h e t m n

namespace PrideBridges
variable {C : ReciprocityBridges B K} (G : PrideBridges C)
theorem III34 (h e : M.Thing) (t : M.Time) (m n : Nat) (greater : m < n)
    (low : G.representedLove h e t m) (high : G.representedLove h e t n)
    (love : D.Loves h e t) (sim : C.similarPersons h e)
    (scope : K.noPriorAffectToward h e t ∨ C.alternativeToNeutrality h e t)
    (credit : C.seeksCreditInTheirView h e t) :
    ∃ j k, G.gloryLevel h e t m j ∧ G.gloryLevel h e t n k ∧ j < k := by
  have aim := C.III33 h e t love sim scope credit
  obtain ⟨a,helpA⟩ := G.b34GreaterReceptionAidsEffort h e t m aim low
  obtain ⟨b,helpB⟩ := G.b34GreaterReceptionAidsEffort h e t n aim high
  obtain ⟨j,joyJ⟩ := G.b34SelfConsideration h e t m a helpA
  obtain ⟨k,joyK⟩ := G.b34SelfConsideration h e t n b helpB
  exact ⟨j,k,G.b34NamesSelfJoyGlory h e t m j joyJ,G.b34NamesSelfJoyGlory h e t n k joyK,
    G.b34SelfJoyOrder h e t m n a b j k (G.b34EffortOrder h e t m n a b greater low high helpA helpB) helpA helpB joyJ joyK⟩
end PrideBridges

structure RivalryBridges (S : SocialBridges V) where
  imaginesComparableBond : M.Thing → M.Thing → M.Thing → M.Time → Prop
  previouslyExclusive : M.Thing → M.Thing → M.Time → Prop
  rivalEnjoyment : M.Thing → M.Thing → M.Thing → M.Time → Prop
  b35AppetiteIsBlocked :
    ∀ h loved rival t, D.Loves h loved t → previouslyExclusive h loved t →
      imaginesComparableBond h loved rival t →
      ∃ x, D.Harm h x t ∧ E.attributesExternally h loved x t ∧ E.attributesExternally h rival x t
  b35RivalEnjoymentCountsAsImaginedBenefit :
    ∀ h loved rival t, rivalEnjoyment h loved rival t → ∃ x n, S.imaginesBenefit h rival x n t

namespace RivalryBridges
variable {S : SocialBridges V} (G : RivalryBridges S)
theorem III35 (h loved rival : M.Thing) (t : M.Time)
    (love : D.Loves h loved t) (old : G.previouslyExclusive h loved t)
    (image : G.imaginesComparableBond h loved rival t) (enjoys : G.rivalEnjoyment h loved rival t) :
    D.Hates h loved t ∧ D.Hates h rival t ∧
      ∃ x n, S.imaginesBenefit h rival x n t ∧ D.Harm h x t := by
  obtain ⟨y,sad,a,b⟩ := G.b35AppetiteIsBlocked h loved rival t love old image
  have hated : D.Hates h rival t := ⟨y,sad,b⟩
  obtain ⟨x,n,joy⟩ := G.b35RivalEnjoymentCountsAsImaginedBenefit h loved rival t enjoys
  exact ⟨⟨y,sad,a⟩,hated,⟨x,n,joy,(SocialBridges.III23 V S h rival x n t hated).2 joy⟩⟩
end RivalryBridges

structure CircumstanceBridges (B : ConductBridges V) where
  recallsEnjoyment : M.Thing → M.Thing → M.Time → Prop
  originallyPresentWith : M.Thing → M.Thing → M.Thing → Prop
  identifiesAsAbsent : M.Thing → M.Thing → M.Time → Prop
  desireToRecoverBundle : M.Thing → M.Thing → M.Time → Prop
  b36OriginalCooccurrenceAssociatesPresentCircumstance :
    ∀ h e x t, recallsEnjoyment h e t → originallyPresentWith h e x →
      ∃ y, D.AccidentallyElicits h x y t ∧ D.Benefit h y t
  b36PromotingEveryCircumstanceFormsBundle :
    ∀ h e t, recallsEnjoyment h e t → (∀ x, originallyPresentWith h e x → B.intendsToBringAbout h x t) →
      desireToRecoverBundle h e t
  b36cBundleAndAbsenceYieldLocalLoveAndLossImage :
    ∀ h e x t, desireToRecoverBundle h e t → originallyPresentWith h e x → identifiesAsAbsent h x t →
      D.Loves h x t ∧ ∃ y, V.picturesDestroyed h x y t

namespace CircumstanceBridges
variable {B : ConductBridges V} (G : CircumstanceBridges B)
theorem III36 (h e : M.Thing) (t : M.Time) (recalls : G.recallsEnjoyment h e t) :
    G.desireToRecoverBundle h e t := by
  apply G.b36PromotingEveryCircumstanceFormsBundle h e t recalls
  intro x before
  obtain ⟨y,acc,positive⟩ := G.b36OriginalCooccurrenceAssociatesPresentCircumstance h e x t recalls before
  exact B.III28Promote h x y t positive (D.noticeAssociatedSource h x y t acc.1)

theorem III36c (h e x : M.Thing) (t : M.Time) (recalls : G.recallsEnjoyment h e t)
    (before : G.originallyPresentWith h e x) (absent : G.identifiesAsAbsent h x t) :
    ∃ y, V.picturesDestroyed h x y t ∧ D.Harm h y t := by
  obtain ⟨love,y,loss⟩ := G.b36cBundleAndAbsenceYieldLocalLoveAndLossImage h e x t (G.III36 h e t recalls) before absent
  exact ⟨y,loss,(V.III19 h x y t love).1 loss⟩
end CircumstanceBridges

inductive MotivationSource | joy | sorrow | love | hate

structure MotivationScale where
  affectToRelevantPower : MotivationSource → Nat → Nat
  relevantPowerToEffort : MotivationSource → Nat → Nat
  affectOrder : ∀ s m n, m < n → affectToRelevantPower s m < affectToRelevantPower s n
  effortOrder : ∀ s m n, m < n → relevantPowerToEffort s m < relevantPowerToEffort s n

def MotivationScale.desireScale (S : MotivationScale) (s : MotivationSource) (n : Nat) : Nat :=
  S.relevantPowerToEffort s (S.affectToRelevantPower s n)

theorem III37 (S : MotivationScale) (s : MotivationSource) (m n : Nat) (more : m < n) :
    S.desireScale s m < S.desireScale s n :=
  S.effortOrder s _ _ (S.affectOrder s m n more)

theorem responsiveButSaturatedEffortDoesNotStrictlyIncrease :
    ∃ f : Nat → Nat, f 0 < f 1 ∧ f 1 = f 2 :=
  ⟨fun n => min n 1, by decide, by decide⟩
end EthicaPartIII
#print axioms EthicaPartIII.PrideBridges.III34
#print axioms EthicaPartIII.RivalryBridges.III35
#print axioms EthicaPartIII.CircumstanceBridges.III36
#print axioms EthicaPartIII.CircumstanceBridges.III36c
#print axioms EthicaPartIII.III37
