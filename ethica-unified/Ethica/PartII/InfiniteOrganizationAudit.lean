import Ethica.PartII.BodyOrganization

namespace EthicaPartII.BodyAudit
open Organization

theorem finitePrefixesWithoutGlobalDescent :
    (∀ n : Nat, ∃ f : Nat → Nat, ∀ k, k < n → f (k+1) < f k) ∧
    ¬ ∃ f : Nat → Nat, ∀ k, f (k+1) < f k := by
  constructor
  · intro n
    refine ⟨fun k => n-k,?_⟩
    intro k hk
    change n - (k+1) < n - k
    omega
  · rintro ⟨f,step⟩
    have bound : ∀ k, f k + k ≤ f 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have descend := step k
        omega
    have overflow := bound (f 0 + 1)
    omega

/-- Existing global states preserve this signature if every pair of
    roles is jointly seen at a stage, with both tests preserved there.
    This does not construct a global state or classify it as a body. -/
theorem pairwiseCoverPreservesGivenGlobalShape
    {Thing Role : Type} (before after : Organization Thing Role)
    (covers : Nat → Role → Prop)
    (pairwise : ∀ r s, ∃ n, covers n r ∧ covers n s)
    (localTests : ∀ n r s, covers n r → covers n s →
      before.adjacent r s = after.adjacent r s ∧
      before.rate r * after.rate s = after.rate r * before.rate s) :
    SameForm before after := by
  have all (r s : Role) : before.adjacent r s = after.adjacent r s ∧
      before.rate r * after.rate s = after.rate r * before.rate s := by
    obtain ⟨n,hr,hs⟩ := pairwise r s
    exact localTests n r s hr hs
  exact ⟨fun r s => (all r s).1,fun r s => (all r s).2⟩
end EthicaPartII.BodyAudit
