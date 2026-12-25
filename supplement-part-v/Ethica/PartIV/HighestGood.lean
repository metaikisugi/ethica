import Ethica.PartIV.Understanding

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} {A : EthicaPartIII.Vocabulary N}
variable {V : Vocabulary A} {C : ConatusVocabulary A} {K : PracticalEssence V C}

structure HighestUnderstanding (U : Understanding V C K) where
  knowledgeObject : M.Thing → M.Thing → Prop
  understandingRank : M.Thing → M.Thing → Nat
  goodRank : M.Thing → M.Thing → Nat
  virtueRank : M.Thing → M.Thing → Nat
  b28GodKnowableAndBeneficialHere : ∀ h g, M.God g → N.human h →
    V.Good h g
  b28KnownGoodObjectActuallyExists : ∀ h x,
    V.Good h x → U.contributesToUnderstanding h x → M.Exists x
  b28VirtuousKnowledgeObjectActuallyExists : ∀ h x,
    V.VirtuousPower h x → knowledgeObject h x → M.Exists x
  b28GodUnderstandingHasAdequateEffect : ∀ h g, M.God g → N.human h →
    ∃ e i, V.VirtuousPower h e ∧ knowledgeObject h e ∧
      M.ideatum i = .existence g ∧ N.perceivesOccurrenceIdea h i ∧ N.AdequateIdea i ∧
      understandingRank h e = understandingRank h g
  b28DependenceBoundsObjectRank : ∀ h g x,
    M.God g → M.ConceivedThroughGod g x → understandingRank h x ≤ understandingRank h g
  b28GoodComparisonRespectsUnderstandingRank : ∀ h x y,
    V.Good h x → V.Good h y → U.contributesToUnderstanding h x →
      U.contributesToUnderstanding h y → understandingRank h x ≤ understandingRank h y →
      goodRank h x ≤ goodRank h y
  b28VirtueComparisonRespectsUnderstandingRank : ∀ h x y,
    V.VirtuousPower h x → V.VirtuousPower h y → knowledgeObject h x → knowledgeObject h y →
      understandingRank h x ≤ understandingRank h y → virtueRank h x ≤ virtueRank h y

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val}
variable {V : Vocabulary A} {C : ConatusVocabulary A} {K : PracticalEssence V C}
variable (U : Understanding V C K) (B : C.ConatusBridges) (G : HighestUnderstanding U)

include B in
theorem IV28 (h : S.val.val.Thing) (human : T.val.val.human h)
    (actual : S.val.val.Exists h) (nongod : ∀ g, S.val.val.God g → h ≠ g) :
    ∃ g e i, S.val.val.God g ∧ V.Good h g ∧ V.VirtuousPower h e ∧
      S.val.val.ideatum i = .existence g ∧ T.val.val.perceivesOccurrenceIdea h i ∧ T.val.val.AdequateIdea i ∧
      (∀ x, V.Good h x → G.goodRank h x ≤ G.goodRank h g) ∧
      (∀ x, V.VirtuousPower h x → G.knowledgeObject h x → G.virtueRank h x ≤ G.virtueRank h e) := by
  obtain ⟨g,hg,_,link,_⟩ := EthicaPartI.Extended.I15 S
  have good := G.b28GodKnowableAndBeneficialHere h g hg human
  obtain ⟨e,i,virt,knowledge,ideatum,seen,adequate,rankEq⟩ :=
    G.b28GodUnderstandingHasAdequateEffect h g hg human
  refine ⟨g,e,i,hg,good,virt,ideatum,seen,adequate,?_,?_⟩
  · intro x gx
    have contrib := (IV27 S T U B h x actual nongod).1 gx
    have godContrib := (IV27 S T U B h g actual nongod).1 good
    have bound := G.b28DependenceBoundsObjectRank h g x hg
      (link x (G.b28KnownGoodObjectActuallyExists h x gx contrib)).2
    exact G.b28GoodComparisonRespectsUnderstandingRank h x g gx good contrib godContrib bound
  · intro x vx knowledgeX
    have bound := G.b28DependenceBoundsObjectRank h g x hg
      (link x (G.b28VirtuousKnowledgeObjectActuallyExists h x vx knowledgeX)).2
    exact G.b28VirtueComparisonRespectsUnderstandingRank h x e vx virt knowledgeX knowledge (by simpa only [rankEq] using bound)

end Extended

/-- Being a source on which all objects depend is not by itself a ranking law. -/
theorem universalConceptualDependenceDoesNotRankObjects :
    ∃ depends : Bool → Bool → Prop, ∃ rank : Bool → Nat,
      (∀ x, depends x false) ∧ rank false < rank true :=
  ⟨fun _ g => g = false,fun x => if x then 1 else 0,fun _ => rfl,by decide⟩

end EthicaPartIV
#print axioms EthicaPartIV.Extended.IV28
