import Ethica.Pure.CommonSystem

namespace EthicaPure

/-- Only the raw comparison coordinates and the explicitly printed IV axiom.
The use of natural-number ranks is an interpretation, not a textual claim
that nature's power has a natural-number metric. -/
structure SourceIV extends System where
  individual : I.val.Thing → Prop
  powerRank : I.val.Thing → Nat
  canDestroy : I.val.Thing → I.val.Thing → Prop
  a1 : ∀ x, individual x → ∃ y, individual y ∧ powerRank x < powerRank y ∧ canDestroy y x

namespace SourceIV
variable (S : SourceIV)

/-- IV.3, order interpretation: each individual has a sequence of stronger
external individuals with arbitrary finite separation in the rank order.
No claim that a later individual destroys the original one follows. -/
theorem iv03UnboundedExternalRank (h : S.I.val.Thing) (individual : S.individual h) :
    (∃ y, S.individual y ∧ y ≠ h ∧
          S.powerRank h < S.powerRank y ∧ S.canDestroy y h) ∧
    (∀ n : Nat, ∃ y, S.individual y ∧ y ≠ h ∧ S.powerRank h + n < S.powerRank y) := by
  constructor
  · obtain ⟨y,hy,more,can⟩ := S.a1 h individual
    exact ⟨y,hy,fun same => (Nat.lt_irrefl _) (same ▸ more),more,can⟩
  · have sequence (n : Nat) : ∃ y, S.individual y ∧ S.powerRank h + n < S.powerRank y := by
      induction n with
      | zero =>
        obtain ⟨y,hy,more,_⟩ := S.a1 h individual
        exact ⟨y,hy,by simpa using more⟩
      | succ n ih =>
        obtain ⟨y,hy,old⟩ := ih
        obtain ⟨z,hz,newer,_⟩ := S.a1 y hy
        exact ⟨z,hz,by omega⟩
    intro n
    obtain ⟨y,hy,more⟩ := sequence n
    refine ⟨y,hy,?_,more⟩
    intro same
    have impossible := same ▸ more
    omega
end SourceIV
end EthicaPure

#print axioms EthicaPure.SourceIV.iv03UnboundedExternalRank
