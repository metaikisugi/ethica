import Ethica.Closed.FeatureFreedomModel

namespace EthicaClosed.Audit
open EthicaPartI EthicaPartII EthicaPartII.Audit EthicaPartV

/-- Local scope check: the witness includes a second actual exercise
of the person's own power, which is not the intellectual-love effect.
The definition of virtue therefore does not identify every virtuous
effect with this specific love. This is not a refutation of V.42. -/
theorem anotherVirtuousActIsNotThisLoveEffect :
    featurePractical.VirtuousPower (3 : Nat) (7 : Nat) ∧
    featurePractical.VirtuousPower (3 : Nat) (106 : Nat) ∧
    featureAffect.Suffers (3 : Nat) (5 : Nat) ∧
    IntellectuallyLoves featureIntellectualLove (3 : Nat) (0 : Nat) (Sum.inr 6) ∧
    ¬ ∃ q, IntellectuallyLoves featureIntellectualLove (3 : Nat) (0 : Nat) q ∧
      featureEpisode.ideaMode q = (7 : Nat) := by
  have m : featureBase.EffectFollowsFromNature (3 : Nat) (7 : Nat) :=
    .inr ⟨rfl,.inr ⟨by decide,rfl⟩⟩
  have old : featurePractical.VirtuousPower (3 : Nat) (7 : Nat) := ⟨rfl,m,m⟩
  have new := featureV42WithOperativeCoupling.2.1
  have pass := featureV42WithoutCoupling.2.2.1
  refine ⟨old,new,pass,featureIntellectualLoveActuallyOccurs,?_⟩
  rintro ⟨q,love,mode⟩
  have eq : q = (Sum.inr 6 : IdeaCoordinate) := love.1.1.2.1
  subst q
  exact (by decide : (106 : Nat) ≠ 7) mode


/-- The inherited broad nature relation includes a 3-to-4 edge. It
cannot simultaneously be read as a *formal* thought-to-extension
operation explanation for body 4. The earlier III.2 predicates are
not identified with this broad relation in the partial model. -/
theorem broadNatureEdgeDoesNotUseThoughtAsFormalCauseOfBody :
    occurrenceBase.EffectFollowsFromNature (3 : Nat) (4 : Nat) ∧
    featureBase.ofAttribute (3 : Nat) (2 : Nat) ∧
    featureBase.ofAttribute (4 : Nat) (1 : Nat) ∧
    ¬ featureEpisode.formalCauseAsAttribute (0 : Nat) (2 : Nat) (.existence (4 : Nat)) := by
  refine ⟨.inr (.inl ⟨by decide,rfl⟩),⟨by decide,rfl⟩,⟨by decide,rfl⟩,?_⟩
  rintro ⟨_,x,eq,assign⟩
  have e : (4 : Nat) = x := EthicaTarget.existence.inj eq
  subst x
  exact (by decide : (2 : Nat) ≠ 1) assign.2

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.anotherVirtuousActIsNotThisLoveEffect

#print axioms EthicaClosed.Audit.broadNatureEdgeDoesNotUseThoughtAsFormalCauseOfBody
