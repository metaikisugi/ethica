/- II.43, CNR 2949–2963. Local interpretation granting formal
reflection for the actual idea, not merely for the idea of a mind.
The common divine order is not defined to encode the finite locus. -/
namespace EthicaOriginalLocal

private abbrev global43 (_ : Fin 2) : Prop := True
private abbrev adequate43 (_ : Fin 2) : Prop := True
private abbrev true43 (_ : Fin 2) : Prop := True
private abbrev explanation43 (_ : Fin 2) : Unit := ()
private abbrev owns43 (h : Bool) (i : Fin 2) : Prop := (decide (i = 1) : Bool) = h
private abbrev seen43 (h : Bool) (i : Fin 2) : Prop := (decide (i = 1) : Bool) = h
private abbrev refers43 (i k : Fin 2) : Prop := k.val = 1 - i.val

/-- A reflection exists for each actual idea in God's common formal
order and is even true and adequate. II.11c identifies finite
perception with the relevant divine perspective, and the local
adequate-to-true rule holds. The reflection need not be perceived by
the particular mind that perceives the idea being reflected upon. -/
theorem ii43FormalReflectionNeedNotStayInSameMind :
    (∀ i, global43 i → ∃ k, refers43 i k ∧ global43 k ∧ adequate43 k ∧ true43 k ∧
      explanation43 i = explanation43 k) ∧
    (∀ h i, owns43 h i ↔ seen43 h i) ∧
    (∀ h i, owns43 h i → adequate43 i → true43 i) ∧
    (seen43 false 0 ∧ adequate43 0 ∧ true43 0) ∧
    ¬ ∃ k, refers43 0 k ∧ seen43 false k := by
  refine ⟨?_,fun _ _ => Iff.rfl,fun _ _ _ _ => trivial,⟨rfl,trivial,trivial⟩,?_⟩
  · intro i _
    let k : Fin 2 := ⟨1 - i.val, Nat.lt_of_le_of_lt (Nat.sub_le ..) (by decide)⟩
    exact ⟨k,rfl,trivial,trivial,trivial,rfl⟩
  · rintro ⟨k,refHK,seen⟩
    have equal : k = 1 := Fin.ext refHK
    subst k
    exact Bool.noConfusion seen

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii43FormalReflectionNeedNotStayInSameMind
