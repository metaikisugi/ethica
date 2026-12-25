namespace EthicaOriginalLocal

/-- Bodily part structure is genuine and nested. The bodily causal
    connection is mirrored bijectively by an ideational connection. -/
def ii15BodyPart (p b : Nat) : Prop := p = 2*b+1 ∨ p = 2*b+2
def ii15IdeaTarget (i : Nat) : Nat := i
def ii15CausalOrder := ii15BodyPart
def ii15IdeaOrder (i j : Nat) : Prop :=
  ii15CausalOrder (ii15IdeaTarget i) (ii15IdeaTarget j)
def ii15InComprehensive (_ : Nat) : Prop := True
def ii15IdeaPart (p j : Nat) : Prop := j = 9 ∧ ii15BodyPart p j

/-- In the causal-order reading of II.7, even exact order concordance
    and every part's idea do not imply that the body's idea is composed
    of them. Mental mereology itself is nonempty. -/
theorem ii15SameOrderAndNestedPartsNeedNotMakeThePrimaryIdeaComposite :
    (∀ b, ∃ p q, p ≠ q ∧ b < p ∧ b < q ∧ ii15BodyPart p b ∧ ii15BodyPart q b) ∧
    (∀ b, ∃ i, ii15IdeaTarget i = b ∧ ii15InComprehensive i) ∧
    (∀ p b, ii15CausalOrder p b ↔ ii15IdeaOrder p b) ∧
    ii15IdeaPart 19 9 ∧
    ii15IdeaTarget 0 = 0 ∧
    (∀ i, ¬ ii15IdeaPart i 0) := by
  refine ⟨?_,fun b => ⟨b,rfl,trivial⟩,fun _ _ => Iff.rfl,⟨rfl,.inl rfl⟩,rfl,
    fun _ h => (by decide : (0 : Nat) ≠ 9) h.1⟩
  intro b
  exact ⟨2*b+1,2*b+2,by omega,by omega,by omega,.inl rfl,.inr rfl⟩

theorem ii15MereologicalTransportPreservesPlurality {B I : Type}
    (bodyPart : B → B → Prop) (ideaPart : I → I → Prop)
    (representedBy : B → I) (injective : ∀ p q, representedBy p = representedBy q → p = q)
    (transport : ∀ p b, bodyPart p b → ideaPart (representedBy p) (representedBy b))
    (b p q : B) (different : p ≠ q) (hp : bodyPart p b) (hq : bodyPart q b) :
    ∃ i j, i ≠ j ∧ ideaPart i (representedBy b) ∧ ideaPart j (representedBy b) :=
  ⟨representedBy p,representedBy q,fun eq => different (injective p q eq),transport p b hp,transport q b hq⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii15SameOrderAndNestedPartsNeedNotMakeThePrimaryIdeaComposite
#print axioms EthicaOriginalLocal.ii15MereologicalTransportPreservesPlurality
