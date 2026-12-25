import Ethica.Pure.AgencyScopes

namespace EthicaPure.System
variable (S : System)

/-- A common event record for II.19, II.22, II.23, and II.26. The
body, modification, mind and idea remain the same along every route. -/
structure PerceptEvent (mind body : S.I.val.Thing) where
  modification : S.I.val.Thing
  idea : S.I.val.Idea
  sensed : S.N.sensedAffection mind body modification
  bodyChanged : S.affect.isBodilyModificationOf modification body
  presented : S.HeldPresentation mind modification idea

/-- II.19 records which body is known through a given affection.
It does not infer an event from a human being's actual existence. -/
theorem ii19BodyAwarenessHasAffectionWitness
    (mind body : S.I.val.Thing) (p : S.PerceptEvent mind body) :
    S.N.sensedAffection mind body p.modification ∧
      S.affect.isBodilyModificationOf p.modification body ∧ S.HeldPresentation mind p.modification p.idea :=
  ⟨p.sensed,p.bodyChanged,p.presented⟩

/-- Reflexivity of presentation form, as in II.21s, is represented
by an iteration count over the same idea, not an assumption that
there is an infinite list of numerically distinct actual idea tokens. -/
inductive FormReading {mind body : S.I.val.Thing} (p : S.PerceptEvent mind body) :
    Nat → S.I.val.Idea → Prop where
  | first : FormReading p 0 p.idea
  | reflect {n i} : FormReading p n i → FormReading p (n+1) i

theorem ii22AnyFiniteReflectionKeepsItsAffectionIdea
    {mind body : S.I.val.Thing} (p : S.PerceptEvent mind body) (n : Nat) :
    ∃ i, S.FormReading p n i ∧ S.HeldPresentation mind p.modification i := by
  induction n with
  | zero => exact ⟨p.idea,.first,p.presented⟩
  | succ n ih =>
    obtain ⟨i,f,presented⟩ := ih
    exact ⟨i,.reflect f,presented⟩

/-- For this form-only reflexive route, no new bodily event appears,
nor does the idea change referent. This leaves open self-knowledge
through additional inputs or fuller adequacy. -/
theorem ii23ReflexiveRouteRecoversSameAffection
    {mind body : S.I.val.Thing} (p : S.PerceptEvent mind body)
    {n : Nat} {i : S.I.val.Idea} (form : S.FormReading p n i) :
    i = p.idea ∧ ∃ e, S.N.sensedAffection mind body e ∧ S.HeldPresentation mind e i := by
  have restores : i = p.idea := by
    induction form with
    | first => rfl
    | reflect _ ih => exact ih
  refine ⟨restores,?_⟩
  subst i
  have report := S.ii19BodyAwarenessHasAffectionWitness mind body p
  exact ⟨p.modification,report.1,report.2.2⟩

/-- II.26 causal route with a typed external body presentation and an
idea of the very modification. Part I A4 enters through the already
proved canonical II.7 link rather than through another causal axiom. -/
theorem ii26ExternalCauseKnownThroughEmbodiedEvent
    {mind body : S.I.val.Thing} (p : S.PerceptEvent mind body)
    (external : S.BodilyPresentation) (distinct : external.body ≠ body)
    (seenEffect : S.I.val.ideatum p.idea = .existence p.modification)
    (bodyEdge : S.I.val.causes external.body (.existence p.modification)) :
    external.body ≠ body ∧ S.canonicalIdeaEdge external.idea p.idea ∧
      S.I.val.includesInKnowledge (.existence p.modification) external.body := by
  have edge :=
    (S.ii07TaggedCausalOrder external.idea p.idea external.body
      (.existence p.modification) external.represents seenEffect).mpr bodyEdge
  exact ⟨distinct,edge,(S.ii07EdgeSuppliesCausalKnowledge external.idea p.idea external.body
      (.existence p.modification) external.represents seenEffect edge).2⟩

end EthicaPure.System
