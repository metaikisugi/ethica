import Ethica.Closed.FiniteEpistemicScope

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : EthicaClosed.ThroughIIConstitution)
variable (A : AffectionLayer F)

/-- Dependency audit: the current II.29c reconstruction does not
use the isolation flag. This does not establish the conclusion
for an internally ordered comparison in the original text. -/
theorem II29cWithoutIsolationFlag (M₀ : OrdinaryOrderScope F A) (E : ExplanationScope F.N)
    (P : PartScopeBridges A.humanBody E) (X : ExternalScopeBridges A.content E)
    (Y : OwnBodyScopeBridges A.content E) (Q : ClarityVocabulary E)
    (Z : ConfusionBridges A.humanBody A.content E Q)
    (R : ReflectiveAdequacyBridges E) (L : ReflectionLayer F) (K : MetaperceptionBridges F.N L.links)
    (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b j, F.N.directMindObject h b ∧ F.N.primaryIdeaFor j h ∧
      ∀ e o, M₀.receivedEncounter b e o →
        ∃ i k, F.N.occurrenceRepresentedBy i b o ∧ F.N.perceivesOccurrenceIdea h i ∧
          F.M.ideatum k = .existence (F.N.ideaMode i) ∧ F.N.perceivesOccurrenceIdea h k ∧
          ¬ AdequatelyExplains E i e ∧ ¬ AdequatelyExplains E i b ∧
          ¬ AdequatelyExplains E k (F.N.ideaMode j) ∧ ¬ Q.clearAndDistinctQuaMind h i := by
  let anyScope : OrdinaryOrderScope F A := { M₀ with consideredAlone := fun _ _ => True }
  obtain ⟨b,j,own,primary,each⟩ := F.II29c A anyScope E P X Y Q Z R L K h g human actual hg
  exact ⟨b,j,own,primary,fun e o received => each e o received trivial⟩

end EthicaClosed.ThroughIIConstitution
#print axioms EthicaClosed.ThroughIIConstitution.II29cWithoutIsolationFlag
