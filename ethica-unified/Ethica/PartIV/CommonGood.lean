import Ethica.PartIV.SocialAgreement

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} {A : EthicaPartIII.Vocabulary N}
variable {V : Vocabulary A} {C : ConatusVocabulary A} {K : PracticalEssence V C}

structure SharedEnjoyment where
  enjoysJointly : M.Thing → M.Thing → M.Idea → M.Idea → Prop
  enjoymentAccess : M.Thing → M.Idea → Nat

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : Vocabulary A}
variable {C : ConatusVocabulary A} {K : PracticalEssence V C}
variable (U : Understanding V C K) (B : C.ConatusBridges) (G : HighestUnderstanding U)

include B in
theorem IV36 (J : SharedEnjoyment (M := S.val.val))
    (H : HumanEssenceBridges T.val.val) (MB : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (L : InteractionLaws W) (C₀ : AffectionContent W)
    (Q : EssenceInvolvementBridges T.val.val) (G₀ : CommonalityVocabulary T.val.val)
    (K₀ : CommonNotionBridges T.val.val G₀ C₀) (E : DivineKnowledgeBridges T.val.val Q G₀ C₀ K₀)
    (sharedAccess : ∀ h k g i j, T.val.val.human h → T.val.val.human k →
      K₀.isIdeaOfFeature i (E.divineEssenceFeature g) → K₀.isIdeaOfFeature j (E.divineEssenceFeature g) →
      T.val.val.perceivesOccurrenceIdea h i → T.val.val.perceivesOccurrenceIdea k j →
      T.val.val.AdequateIdea i → T.val.val.AdequateIdea j →
      J.enjoysJointly h k i j ∧ J.enjoymentAccess h i = J.enjoymentAccess k j)
    (h k : S.val.val.Thing) (hh : T.val.val.human h) (hk : T.val.val.human k)
    (ah : S.val.val.Exists h) (ak : S.val.val.Exists k)
    (nh : ∀ g, S.val.val.God g → h ≠ g) (nk : ∀ g, S.val.val.God g → k ≠ g) :
    ∃ g i j, S.val.val.God g ∧ V.Good h g ∧ V.Good k g ∧
      (∀ x, V.Good h x → G.goodRank h x ≤ G.goodRank h g) ∧
      (∀ x, V.Good k x → G.goodRank k x ≤ G.goodRank k g) ∧
      K₀.isIdeaOfFeature i (E.divineEssenceFeature g) ∧
      K₀.isIdeaOfFeature j (E.divineEssenceFeature g) ∧
      J.enjoysJointly h k i j ∧ J.enjoymentAccess h i = J.enjoymentAccess k j := by
  obtain ⟨g,_,gG,unique⟩ := EthicaPartI.Extended.I14c1 S
  have identifyGod (x : S.val.val.Thing) (hg : S.val.val.God x) : x = g :=
    unique x (EthicaPartI.Extended.I11GivenCandidate S x hg S.val.val.actualCase
      S.property.b13ActualCaseAdmissible) hg.1
  obtain ⟨g₁,_,_,gg₁,good₁,_,_,_,_,top₁,_⟩ := IV28 S T U B G h hh ah nh
  obtain ⟨g₂,_,_,gg₂,good₂,_,_,_,_,top₂,_⟩ := IV28 S T U B G k hk ak nk
  obtain ⟨d,i,gd,repI,seenI,adeqI⟩ := EthicaPartII.Extended.II47 S T H MB P F O D W L C₀ Q G₀ K₀ E h g hh ah gG
  obtain ⟨e,j,ge,repJ,seenJ,adeqJ⟩ := EthicaPartII.Extended.II47 S T H MB P F O D W L C₀ Q G₀ K₀ E k g hk ak gG
  have eq₁ := identifyGod g₁ gg₁
  have eq₂ := identifyGod g₂ gg₂
  have eqd := identifyGod d gd
  have eqe := identifyGod e ge
  have together := sharedAccess h k g i j hh hk (eqd ▸ repI) (eqe ▸ repJ) seenI seenJ adeqI adeqJ
  exact ⟨g,i,j,gG,eq₁ ▸ good₁,eq₂ ▸ good₂,eq₁ ▸ top₁,eq₂ ▸ top₂,
    eqd ▸ repI,eqe ▸ repJ,together.1,together.2⟩
end Extended

/-- Separate accessibility does not by itself secure joint enjoyment. -/
theorem individualAvailabilityDoesNotEntailJointAvailability :
    ∃ canAccess : Bool → Prop, ∃ canTogether : Bool → Bool → Prop,
      canAccess false ∧ canAccess true ∧ ¬ canTogether false true :=
  ⟨fun _ => True, Eq,trivial,trivial,by decide⟩

end EthicaPartIV
#print axioms EthicaPartIV.Extended.IV36
