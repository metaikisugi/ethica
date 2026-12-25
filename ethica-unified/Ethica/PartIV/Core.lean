import Ethica.PartIII.ActiveAffects

namespace EthicaPartIV
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}

/-- The subject, object, idea, time and operation carriers are those of Parts I–III. -/
structure Vocabulary (_ : EthicaPartIII.Vocabulary N) where
  usefulTo : M.Thing → M.Thing → Prop
  certainlyKnowsUseful : M.Thing → M.Thing → Prop
  blocksHaving : M.Thing → M.Thing → M.Thing → Prop
  certainlyKnowsObstruction : M.Thing → M.Thing → M.Thing → Prop
  byEssenceEntailsExistence : M.Thing → Prop
  byEssenceExcludesExistence : M.Thing → Prop
  knowsCausesSettleProduction : M.Thing → Prop
  pullsToward : M.Thing → M.Thing → M.Operation → Prop
  incompatibleEnds : M.Operation → M.Operation → Prop
  temporalAspect : M.Thing → M.Thing → M.Time → EthicaPartIII.TimeReference → Prop
  appetiteForEnd : M.Thing → M.Operation → Prop
  explicableThroughOwnLaws : M.Thing → M.Thing → Prop
  eligibleSingular : M.Thing → Prop
  powerRank : M.Thing → Nat

namespace Vocabulary
variable {A : EthicaPartIII.Vocabulary N} (V : Vocabulary A)

def Good (h x : M.Thing) : Prop := V.usefulTo h x ∧ V.certainlyKnowsUseful h x
def Bad (h x : M.Thing) : Prop :=
  ∃ y, V.Good h y ∧ V.blocksHaving h x y ∧ V.certainlyKnowsObstruction h x y
def ContingentByEssence (x : M.Thing) : Prop :=
  V.eligibleSingular x ∧ ¬ V.byEssenceEntailsExistence x ∧ ¬ V.byEssenceExcludesExistence x
def PossibleByCauses (x : M.Thing) : Prop := V.eligibleSingular x ∧ ¬ V.knowsCausesSettleProduction x
def OpposedAffects (h x y : M.Thing) : Prop :=
  ∃ d e, V.pullsToward h x d ∧ V.pullsToward h y e ∧ V.incompatibleEnds d e
def AffectForTime (h x : M.Thing) (t : M.Time) (r : EthicaPartIII.TimeReference) : Prop :=
  V.temporalAspect h x t r
def EndAsAppetite (h : M.Thing) (o : M.Operation) : Prop := V.appetiteForEnd h o
def VirtuousPower (h x : M.Thing) : Prop :=
  N.human h ∧ M.EffectFollowsFromNature h x ∧ V.explicableThroughOwnLaws h x

structure DominanceAxiom (C : EthicaPartIII.ConatusVocabulary A) : Prop where
  strongerDestroyer :
    ∀ x, V.eligibleSingular x → ∃ y, V.eligibleSingular y ∧
      V.powerRank x < V.powerRank y ∧ C.destroys y x

theorem IV03 (C : EthicaPartIII.ConatusVocabulary A) (ax : DominanceAxiom V C)
    (x : M.Thing) (singular : V.eligibleSingular x) (n : Nat) :
    ∃ y, V.eligibleSingular y ∧ V.powerRank x + n < V.powerRank y := by
  induction n with
  | zero =>
      obtain ⟨y,sy,more,_⟩ := ax.strongerDestroyer x singular
      exact ⟨y,sy,by simpa using more⟩
  | succ n ih =>
      obtain ⟨y,sy,more⟩ := ih
      obtain ⟨z,sz,moreZ,_⟩ := ax.strongerDestroyer y sy
      exact ⟨z,sz,by omega⟩
/-- The temporal-distance aside models loss of discrimination, not
    equality of actual dates. -/
def apparentDistance (limit realDistance : Nat) : Nat := min limit realDistance

theorem farDatesCanAppearEquallyDistant (limit d e : Nat) (hd : limit ≤ d) (he : limit ≤ e) :
    apparentDistance limit d = apparentDistance limit e := by
  simp [apparentDistance,Nat.min_eq_left hd,Nat.min_eq_left he]

end Vocabulary

/-- Stronger successive causes need not destroy the original bearer directly. -/
theorem adjacentDestructionDoesNotImplyDistantDestruction :
    ∃ destroys : Nat → Nat → Prop, destroys 1 0 ∧ destroys 2 1 ∧ ¬ destroys 2 0 :=
  ⟨fun y x => y = x+1,rfl,rfl,by decide⟩

end EthicaPartIV
#print axioms EthicaPartIV.Vocabulary.IV03
