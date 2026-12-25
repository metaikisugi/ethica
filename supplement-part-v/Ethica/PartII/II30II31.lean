import Ethica.PartII.II28II29

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M) (E : ExplanationScope N)

/-- A duration-relevant cause is a different coordinate from an
    ordinary cause of an entity's existence or activity. -/
structure DurationBridges where
  relatesToDurationEnd : M.Thing → M.Thing → Prop
  finitePerspectiveOnDuration : M.Idea → M.Thing → Prop
  b30ChainHasDurationRelevantEdgeMissingFromPerspective :
    ∀ (w : M.Case) (s : Nat → M.FiniteOperativeState w) (i : M.Idea) (l r : M.Time),
      M.isCase w → N.Duration (s 0).val.1 l r →
      finitePerspectiveOnDuration i (s 0).val.1 →
      (∀ n, (s (n+1)).val.1 ≠ (s n).val.1 ∧
        M.causes (s (n+1)).val.1 (.existence (s n).val.1) ∧
        M.determinesThis (s (n+1)).val.1 (s n).val.1 (s n).val.2) →
      ∃ n, relatesToDurationEnd (s (n+1)).val.1 (s 0).val.1 ∧
        ¬ E.availableInIdea i (s (n+1)).val.1
  b30DurationCauseIsRequired :
    ∀ c x, relatesToDurationEnd c x → E.requiredToExplain x c

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

private theorem I28Chain (w : S.val.val.Case) (hw : S.val.val.isCase w)
    (x : S.val.val.FiniteOperativeState w) :
    ∃ s : Nat → S.val.val.FiniteOperativeState w, s 0 = x ∧
      ∀ n, (s (n+1)).val.1 ≠ (s n).val.1 ∧
        S.val.val.causes (s (n+1)).val.1 (.existence (s n).val.1) ∧
        S.val.val.determinesThis (s (n+1)).val.1 (s n).val.1 (s n).val.2 := by
  classical
  let next (p : S.val.val.FiniteOperativeState w) :=
    Classical.choose (EthicaPartI.Extended.I28FinitePredecessor S w hw p)
  let s : Nat → S.val.val.FiniteOperativeState w := Nat.rec x (fun _ p => next p)
  exact ⟨s,rfl,fun n => Classical.choose_spec (EthicaPartI.Extended.I28FinitePredecessor S w hw (s n))⟩

theorem durationScopeFromI28 (E : ExplanationScope T.val.val)
    (D : DurationBridges T.val.val E)
    (w : S.val.val.Case) (hw : S.val.val.isCase w) (x : S.val.val.FiniteOperativeState w)
    (i : S.val.val.Idea) (l r : S.val.val.Time) (dur : T.val.val.Duration x.val.1 l r)
    (view : D.finitePerspectiveOnDuration i x.val.1) :
    ¬ AdequatelyExplains E i x.val.1 := by
  obtain ⟨s,s0,steps⟩ := I28Chain S w hw x
  obtain ⟨n,dep,absent⟩ := D.b30ChainHasDurationRelevantEdgeMissingFromPerspective
    w s i l r hw (s0.symm ▸ dur) (s0.symm ▸ view) steps
  have needed := D.b30DurationCauseIsRequired (s (n+1)).val.1 (s 0).val.1 dep
  exact fun complete => absent (complete (s (n+1)).val.1 (s0 ▸ needed))

theorem II30 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (K : MindBodyBridges T.val.val)
    (E : ExplanationScope T.val.val) (D : DurationBridges T.val.val E)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b, T.val.val.Body b ∧ T.val.val.directMindObject h b ∧
    ∀ w, S.val.val.isCase w → ∀ o, S.val.val.DeterminateIn w b o →
      ∀ i l r, T.val.val.Duration b l r → D.finitePerspectiveOnDuration i b →
        ¬ AdequatelyExplains E i b := by
  obtain ⟨b,_,_,body,finite,_,_,_,db,_⟩ := II13 S T H B P F O K h g hum actual hg
  refine ⟨b,body,db,?_⟩
  intro w hw o op i l r dur view
  exact durationScopeFromI28 S T E D w hw ⟨(b,o),finite,op⟩ i l r dur view

theorem II31 (E : ExplanationScope T.val.val) (D : DurationBridges T.val.val E)
    (x : S.val.val.Thing) (finite : S.val.val.FiniteDeterminate x)
    (w : S.val.val.Case) (hw : S.val.val.isCase w) (o : S.val.val.Operation)
    (op : S.val.val.DeterminateIn w x o)
    (i : S.val.val.Idea) (l r : S.val.val.Time) (dur : T.val.val.Duration x l r)
    (view : D.finitePerspectiveOnDuration i x) :
    ¬ AdequatelyExplains E i x :=
  durationScopeFromI28 S T E D w hw ⟨(x,o),finite,op⟩ i l r dur view

def EpistemicallyContingentInDuration (E : ExplanationScope T.val.val)
    (i : S.val.val.Idea) (x : S.val.val.Thing) : Prop := ¬ AdequatelyExplains E i x

/-- The corollary's epistemic use of contingency is compatible with
    invariance across cases which express the same divine order. -/
theorem II31c (E : ExplanationScope T.val.val) (D : DurationBridges T.val.val E)
    (x : S.val.val.Thing) (finite : S.val.val.FiniteDeterminate x)
    (w v : S.val.val.Case) (hw : S.val.val.isCase w) (hv : S.val.val.isCase v)
    (same : S.val.val.sameDivineOrder w v) (o : S.val.val.Operation)
    (op : S.val.val.DeterminateIn w x o)
    (i : S.val.val.Idea) (l r : S.val.val.Time) (dur : T.val.val.Duration x l r)
    (view : D.finitePerspectiveOnDuration i x) :
    EpistemicallyContingentInDuration S T E i x ∧ (S.val.val.existsIn w x ↔ S.val.val.existsIn v x) := by
  obtain ⟨_,_,invariant⟩ := EthicaPartI.Extended.I29 S
  exact ⟨II31 S T E D x finite w hw o op i l r dur view,(invariant x finite.1 w v hw hv same).1⟩

end Extended

/-- An indefinitely iterable causal relation does not determine which
    of its edges bears on a duration end, much less which is unknown. -/
theorem infinitePredecessorChainNeedNotHaveMissingDurationCause :
    ∃ causes durationRelevant known : Nat → Prop,
      (∀ n, causes (n+1)) ∧ (∀ n, durationRelevant n → known n) :=
  ⟨fun _ => True,fun n => n = 0,fun _ => True,fun _ => trivial,fun _ _ => trivial⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II30
#print axioms EthicaPartII.Extended.II31c
