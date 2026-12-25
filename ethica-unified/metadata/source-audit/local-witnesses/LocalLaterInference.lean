namespace OwnProofLater

/-- Chapter IV 63 uses III.3 and III.59 on the same motivating episode.
The affect definition identifies that episode's fear as sadness. -/
theorem iv63RetainedGroundsSuffice
    {Reason Active Joy Desire Sadness Fear : Prop}
    (iii3 : Reason → Active)
    (iii59 : Active → Joy ∨ Desire)
    (fearDefinition : Fear → Sadness)
    (joyNotSadness : Joy → ¬ Sadness)
    (desireNotSadnessInSameKind : Desire → ¬ Sadness)
    (fear : Fear) : ¬ Reason := by
  intro reason
  have sad := fearDefinition fear
  exact (iii59 (iii3 reason)).elim (fun hj => joyNotSadness hj sad)
    (fun hd => desireNotSadnessInSameKind hd sad)

/-- V.11: more contributing causes and a higher intensity at the shared
time need not increase the number of times at which the image occurs.
Positive contributions and strictly greater intensity (V.8) are granted. -/
theorem v11MoreSupportCanCoincideInTime :
    ∃ narrow wide : List (Nat × Nat),
      narrow.length < wide.length ∧
      (∀ p ∈ narrow, 0 < p.2) ∧ (∀ p ∈ wide, 0 < p.2) ∧
      ((narrow.map Prod.snd).sum < (wide.map Prod.snd).sum) ∧
      ¬ ((narrow.map Prod.fst).eraseDups.length < (wide.map Prod.fst).eraseDups.length) := by
  refine ⟨[(0,1)],[(0,1),(0,1)],by decide,?_,?_,by decide,by decide⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    decide
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | hp <;> subst p <;> decide

/-- V.13: every linked image really can recall the target when it occurs
(II.18 local implication). Two linked images can have the same complete
schedule while there is still a non-occurrence at a distinct time. -/
theorem v13RecallImplicationsDoNotSeparateOccurrences :
    ∃ (narrow : Fin 1 → Bool → Prop) (wide : Fin 2 → Bool → Prop)
      (occursNarrow occursWide : Bool → Prop),
      (∀ source t, narrow source t → occursNarrow t) ∧
      (∀ source t, wide source t → occursWide t) ∧
      ∃ a b : Fin 2, a ≠ b ∧ wide a false ∧ wide b false ∧
        occursNarrow false ∧ ¬ occursNarrow true ∧
        ∀ t, occursNarrow t ↔ occursWide t := by
  exact ⟨fun _ t => t = false,fun _ t => t = false,
    fun t => t = false,fun t => t = false,fun _ _ h => h,fun _ _ h => h,
    0,1,by decide,rfl,rfl,rfl,by decide,fun _ => Iff.rfl⟩

end OwnProofLater
#print axioms OwnProofLater.iv63RetainedGroundsSuffice
#print axioms OwnProofLater.v11MoreSupportCanCoincideInTime
#print axioms OwnProofLater.v13RecallImplicationsDoNotSeparateOccurrences
