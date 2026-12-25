namespace EthicaOriginalLocal

/-- Positive formal error is not merely a real mode carrying a mistaken
    finite judgment. Its positivity would have to make the same idea
    false in the asserted complete interpretation. -/
theorem ii33FromExactInGodAndTruth {Idea : Type}
    (inGod trueIdea positiveError : Idea → Prop)
    (i15 : ∀ i, positiveError i → inGod i)
    (ii32 : ∀ i, inGod i → trueIdea i)
    (formalError : ∀ i, positiveError i → ¬ trueIdea i) :
    ¬ ∃ i, positiveError i :=
  fun ⟨i,h⟩ => formalError i h (ii32 i (i15 i h))

theorem ii34FromMindQualificationAndDivineTruth {Idea : Type}
    (inMind quaMind complete trueIdea : Idea → Prop)
    (ii11c : ∀ i, inMind i ↔ quaMind i)
    (ii32 : ∀ i, quaMind i → complete i → trueIdea i)
    (i : Idea) (inFiniteMind : inMind i) (adequate : complete i) :
    trueIdea i := ii32 i ((ii11c i).mp inFiniteMind) adequate

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii33FromExactInGodAndTruth
#print axioms EthicaOriginalLocal.ii34FromMindQualificationAndDivineTruth
