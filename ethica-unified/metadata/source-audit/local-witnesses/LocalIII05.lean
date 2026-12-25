import Ethica.Closed.FeatureFreedomModel

namespace EthicaOriginalLocal
open EthicaPartI EthicaPartIII EthicaClosed.Audit

private def localIII05Within (x b : Nat) : Prop :=
  x = b ∨ ((x = 1 ∨ x = 2) ∧ b = 3)

/-- A destructive power of one item against another is distinct from
a destructive power against the common bearer itself. -/
def localIII05Conatus : ConatusVocabulary featureAffect where
  remainsWithin := localIII05Within
  destroys (x y : Nat) := x = 1 ∧ y = 2
  definitionAffirmsNature _ := True
  cooccursInBearer x y b := x ≠ y ∧ localIII05Within x b ∧ localIII05Within y b
  opposes (x y : Nat) := x = 2 ∧ y = 1
  tendsToPersist _ := True
  effectOfActualEssence := featureBase.EffectFollowsFromNature
  effectOfPersistence := featureBase.EffectFollowsFromNature

theorem localIII05PriorIII04 :
    ∀ x c, featureBase.Exists x → localIII05Conatus.remainsWithin c x →
      ¬ localIII05Conatus.destroys c x := by
  intro x c _ place hit
  have one : c = (1 : Nat) := hit.1
  have two : x = (2 : Nat) := hit.2
  subst c; subst x
  rcases place with eq | outside
  · exact (by decide : (1 : Nat) ≠ 2) eq
  · exact (by decide : (2 : Nat) ≠ 3) outside.2

/-- CNR 3742–3745. Even with III.4 true of every bearer and factor,
co-occurrence plus asymmetric destructive power need not supply any
internal destroyer of the bearer itself. -/
theorem iii05DestroyingOneCooccurringItemNeedNotDestroyBearer :
    (∀ x c, featureBase.Exists x → localIII05Conatus.remainsWithin c x →
      ¬ localIII05Conatus.destroys c x) ∧
    featureBase.Exists (3 : Nat) ∧ featureBase.Exists (1 : Nat) ∧ featureBase.Exists (2 : Nat) ∧
    localIII05Conatus.cooccursInBearer (1 : Nat) (2 : Nat) (3 : Nat) ∧
    localIII05Conatus.destroys (1 : Nat) (2 : Nat) ∧
    ¬ ∃ c, localIII05Conatus.remainsWithin c (3 : Nat) ∧
      localIII05Conatus.destroys c (3 : Nat) := by
  refine ⟨localIII05PriorIII04,trivial,trivial,trivial,⟨(by decide : (1 : Nat) ≠ 2),.inr ⟨.inl rfl,rfl⟩,.inr ⟨.inr rfl,rfl⟩⟩,
    ⟨rfl,rfl⟩,?_⟩
  rintro ⟨_,within,harm⟩
  exact localIII05PriorIII04 _ _ trivial within harm

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iii05DestroyingOneCooccurringItemNeedNotDestroyBearer
