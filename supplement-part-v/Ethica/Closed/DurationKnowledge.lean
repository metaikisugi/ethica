import Ethica.Closed.FiniteEpistemicScope
import Ethica.PartII.II30II31

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : EthicaClosed.ThroughIIConstitution)

structure DurationScopeLaws (E : ExplanationScope F.N) where
  needsForDuration : F.M.Thing → F.M.Thing → Prop
  considersDuration : F.M.Idea → F.M.Thing → Prop
  beyondLocalHorizon : F.M.Thing → F.M.Idea → F.M.Thing → Prop
  causalHistoryContainsOutsideFactor :
    ∀ (w : F.M.Case) (chain : Nat → F.M.FiniteOperativeState w) (h : F.M.Thing)
      (i : F.M.Idea) (l r : F.M.Time),
      F.M.isCase w → F.N.Duration (chain 0).val.1 l r →
      considersDuration i (chain 0).val.1 → F.N.divineIdeaQuaMind i h →
      (∀ n, F.M.FiniteOperativePredecessor w (chain (n+1)) (chain n)) →
      ∃ n, needsForDuration (chain (n+1)).val.1 (chain 0).val.1 ∧
        beyondLocalHorizon h i (chain (n+1)).val.1
  durationFactorRequiredInExplanation :
    ∀ c x, needsForDuration c x → E.requiredToExplain x c
  factorOutsideHorizonUnavailable :
    ∀ h i c, F.N.divineIdeaQuaMind i h → beyondLocalHorizon h i c → ¬ E.availableInIdea i c

/-- I.28 supplies the actual predecessor construction. Its edges
are not automatically facts that decide an endpoint. One qualifying
duration factor and its unavailability are marked separately. -/
theorem durationWitnessFromFiniteOrder (E : ExplanationScope F.N) (D : DurationScopeLaws F E)
    (h x : F.M.Thing) (w : F.M.Case) (o : F.M.Operation) (i : F.M.Idea) (l r : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (finite : F.M.FiniteDeterminate x)
    (hw : F.M.isCase w) (operative : F.M.DeterminateIn w x o)
    (lasts : F.N.Duration x l r) (view : D.considersDuration i x)
    (seen : F.N.perceivesOccurrenceIdea h i) :
    ¬ F.N.intrinsicNatureFixesDurationEnd x ∧
      (∀ c, F.M.causes c (.existence x) → ¬ F.N.causesExistenceAlsoFixesDurationEnd c x) ∧
      ∃ c, D.needsForDuration c x ∧ E.requiredToExplain x c ∧ ¬ E.availableInIdea i c := by
  let root : F.M.FiniteOperativeState w := ⟨(x,o),finite,operative⟩
  obtain ⟨chain,h0,steps⟩ := EthicaPartI.Extended.I28 F.toThroughII.I w hw root
  have source : (chain 0).val.1 = x :=
    congrArg (fun p : F.M.FiniteOperativeState w => p.val.1) h0
  have qua := ((Extended.II11c F.toThroughII.I F.toThroughII.II
    F.humanOrigin F.constitution F.partInIntellect h human actual).2 i).mpr seen
  have lasts0 : F.N.Duration (chain 0).val.1 l r := source.symm ▸ lasts
  have view0 : D.considersDuration i (chain 0).val.1 := source.symm ▸ view
  obtain ⟨n,relevant,outside⟩ := D.causalHistoryContainsOutsideFactor w chain h i l r hw lasts0 view0 qua steps
  have factor : D.needsForDuration (chain (n+1)).val.1 x := source ▸ relevant
  exact ⟨lasts.2, F.toThroughII.II.val.property.d5 x l r lasts,
    (chain (n+1)).val.1, factor, D.durationFactorRequiredInExplanation _ _ factor,
    D.factorOutsideHorizonUnavailable h i _ qua outside⟩

/-- Specialization to the body's very same constitutive subject.
It does not say that one knows nothing of an elapsed duration. -/
theorem II30 (E : ExplanationScope F.N) (D : DurationScopeLaws F E)
    (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b, F.N.directMindObject h b ∧
      ∀ w o i l r, F.M.isCase w → F.M.DeterminateIn w b o → F.N.Duration b l r →
      D.considersDuration i b → F.N.perceivesOccurrenceIdea h i →
      ∃ c, D.needsForDuration c b ∧ E.requiredToExplain b c ∧ ¬ E.availableInIdea i c := by
  obtain ⟨b,_,_,finite,_,_,own,_,_⟩ := F.II13 h g human actual hg
  refine ⟨b,own,?_⟩
  intro w o i l r hw op lasts view seen
  exact (F.durationWitnessFromFiniteOrder E D h b w o i l r human actual finite hw op lasts view seen).2.2

/-- The same finite-order argument used for our body applies to a
particular external individual. The original inferential direction
does not use the later numbered proposition to prove the earlier. -/
theorem II31 (E : ExplanationScope F.N) (D : DurationScopeLaws F E)
    (h x : F.M.Thing) (w : F.M.Case) (o : F.M.Operation) (i : F.M.Idea) (l r : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (finite : F.M.FiniteDeterminate x)
    (hw : F.M.isCase w) (operative : F.M.DeterminateIn w x o)
    (lasts : F.N.Duration x l r) (view : D.considersDuration i x)
    (seen : F.N.perceivesOccurrenceIdea h i) :
    ¬ F.N.intrinsicNatureFixesDurationEnd x ∧
      (∀ c, F.M.causes c (.existence x) → ¬ F.N.causesExistenceAlsoFixesDurationEnd c x) ∧
      ∃ c, D.needsForDuration c x ∧ E.requiredToExplain x c ∧ ¬ E.availableInIdea i c :=
  F.durationWitnessFromFiniteOrder E D h x w o i l r human actual finite hw operative lasts view seen

/-- Failure to exclude corruption on a finite perspective does not
supply an alternative admissible divine order or a future death.
This is the epistemic sense, made explicit instead of hidden in an
unrestricted independent predicate of metaphysical contingency. -/
theorem II31c (E : ExplanationScope F.N) (D : DurationScopeLaws F E)
    (h x : F.M.Thing) (w : F.M.Case) (o : F.M.Operation) (i : F.M.Idea) (l r : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (finite : F.M.FiniteDeterminate x)
    (hw : F.M.isCase w) (operative : F.M.DeterminateIn w x o)
    (lasts : F.N.Duration x l r) (view : D.considersDuration i x)
    (seen : F.N.perceivesOccurrenceIdea h i) :
    ¬ AdequatelyExplains E i x ∧
      (∀ v, F.M.isCase v → F.M.sameDivineOrder w v →
        (F.M.existsIn w x ↔ F.M.existsIn v x) ∧
        ∀ u, F.M.DeterminateIn w x u ↔ F.M.DeterminateIn v x u) := by
  obtain ⟨c,_,need,missing⟩ :=
    (F.II31 E D h x w o i l r human actual finite hw operative lasts view seen).2.2
  obtain ⟨_,_,invariance⟩ := EthicaPartI.Extended.I29 F.toThroughII.I
  refine ⟨fun full => missing (full c need),?_⟩
  intro v hv same
  have relation := invariance x finite.1 w v hw hv same
  exact ⟨relation.1,fun u => (relation.2 u).1⟩

/-- Indefinitely iterable immediate predecessor need not supply
infinitely many different individuals or any unobserved factor. -/
theorem unendingCausalStepsMayUseOnlyTwoKnownIndividuals :
    ∃ chain : Nat → Bool, (∀ n, chain (n+1) ≠ chain n) ∧
      (∀ n, chain (n+2) = chain n) := by
  let chain : Nat → Bool := Nat.rec false (fun _ b => !b)
  exact ⟨chain,fun n => by change (!(chain n)) ≠ chain n; cases chain n <;> decide,
    fun n => by change (!(!(chain n))) = chain n; cases chain n <;> decide⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.II30
#print axioms EthicaClosed.ThroughIIConstitution.II31
#print axioms EthicaClosed.ThroughIIConstitution.II31c
#print axioms EthicaClosed.ThroughIIConstitution.unendingCausalStepsMayUseOnlyTwoKnownIndividuals
