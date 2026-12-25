namespace OwnProofLater

/-- Grants the universal III.4 conditional and an actual initial existence.
Without the additional cessation-to-destruction rule, bounded persistence
satisfies the conditional. Two cases share the same temporal coordinates. -/
theorem iii08ScopeDoesNotExcludeUndestroyedCessation :
    ∃ (existsAt : Nat → Prop) (internal kills : Bool → Nat → Prop),
      (∀ c t, internal c t → ¬ kills c t) ∧
      (∀ c t, kills c t → ¬ internal c t) ∧
      existsAt 0 ∧ (∀ t, existsAt t ↔ t < 2) ∧
      ¬ (∀ t v, t ≤ v → existsAt t →
        (¬ ∃ c, ¬ internal c v ∧ kills c v) → existsAt v) := by
  refine ⟨fun t => t < 2,fun _ _ => False,fun _ _ => False,
    fun _ _ h => h.elim,fun _ _ h => h.elim,by decide,fun _ => Iff.rfl,?_⟩
  intro persist
  exact (by decide : ¬ (2 : Nat) < 2) (persist 0 2 (by decide) (by decide) (fun ⟨_,_,h⟩ => h))

/-- Grants imitation on the same object, original love, and a distinct
additional supporting cause. They can support precisely the same cases. -/
theorem iii31NewCauseNeedNotEnlargeSupport :
    ∃ (causes : Bool → Bool → Prop) (imaginedLove copiedLove originalLove : Prop),
      imaginedLove ∧ (imaginedLove → copiedLove) ∧ copiedLove ∧ originalLove ∧
      causes false false ∧ causes true false ∧
      ¬ (∃ w, ¬ causes false w ∧ (causes false w ∨ causes true w)) := by
  exact ⟨fun _ w => w = false,True,True,True,trivial,id,trivial,trivial,rfl,rfl,
    fun ⟨_,missing,either⟩ => missing (either.elim id id)⟩

/-- The cited rules about harm and interruption are available. The ends
are actually sought by another permissible means. No end-to-means
selection principle is supplied by those source conclusions. -/
theorem iv46GoalAndFeasibleRemedyDoNotChooseThatRemedy :
    ∃ (related bad rational wantsOthersRelief wantsOwnRelief : Prop)
      (feasible helpsOwn helpsOther chosen turnsHatredIntoLove : Bool → Prop)
      (hateBefore hateAfterReciprocity : Nat),
      related ∧ (related → bad) ∧ bad ∧ rational ∧
      (rational → bad → wantsOwnRelief) ∧ wantsOwnRelief ∧
      (rational → wantsOwnRelief → wantsOthersRelief) ∧ wantsOthersRelief ∧
      feasible true ∧ helpsOwn true ∧ helpsOther true ∧
      turnsHatredIntoLove true ∧ hateBefore < hateAfterReciprocity ∧
      (∀ m, chosen m → feasible m ∧ helpsOwn m ∧ helpsOther m) ∧
      (∃ m, chosen m) ∧ ¬ chosen true := by
  exact ⟨True,True,True,True,True,fun _ => True,fun _ => True,fun _ => True,
    fun m => m = false,fun m => m = true,2,3,trivial,id,trivial,trivial,fun _ _ => trivial,trivial,
    fun _ _ => trivial,trivial,trivial,trivial,trivial,rfl,by decide,fun _ _ => ⟨trivial,trivial,trivial⟩,
    ⟨false,rfl⟩,by decide⟩

/-- Relative attribution decreases once the newly assigned share is
positive and the same total share is conserved, with unchanged magnitude. -/
theorem iii48ProportionalWithConservedAttribution
    (m before remaining other : Nat) (matter : 0 < m) (otherPos : 0 < other)
    (balanced : remaining + other = before) :
    m * remaining < m * before := by
  apply Nat.mul_lt_mul_of_pos_left _ matter
  omega

end OwnProofLater
#print axioms OwnProofLater.iii08ScopeDoesNotExcludeUndestroyedCessation
#print axioms OwnProofLater.iii31NewCauseNeedNotEnlargeSupport
#print axioms OwnProofLater.iv46GoalAndFeasibleRemedyDoNotChooseThatRemedy
#print axioms OwnProofLater.iii48ProportionalWithConservedAttribution
