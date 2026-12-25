import Ethica.Pure.AffectiveUnderstanding

namespace EthicaPure.System
variable (S : System)

/-- One mental presentation of the indexed bodily modification. It
is not an identity between that presentation and its causal ground. -/
def HeldPresentation (h episode : S.I.val.Thing) (i : S.I.val.Idea) : Prop :=
  S.N.ideaHeldBy i h ∧ S.affect.ideaOfModification i episode

def EvaluativeEpisode (h e : S.I.val.Thing) (t : S.I.val.Time) : Prop :=
  (S.enjoyed h e t ∧ S.Good h e) ∨ (S.saddened h e t ∧ S.Bad h e)

/-- IV.8 limited to the awareness component, with valence and warranted
evaluation kept distinct. Does not say all joy is known or adequate. -/
theorem iv08EvaluatedAffectCanBeAwarenessWithPassivity
    (h b e : S.I.val.Thing) (i : S.I.val.Idea) (t v : S.I.val.Time)
    (evaluated : S.EvaluativeEpisode h e v)
    (readout : S.HeldPresentation h e i)
    (affect : S.affect.PassiveAffect b e i t v) :
    (∃ j, S.HeldPresentation h e j) ∧
      ((S.enjoyed h e v ∧ S.Good h e) ∨ (S.saddened h e v ∧ S.Bad h e)) ∧
      ¬ S.affect.AdequateCause b e :=
  ⟨⟨i,readout⟩,evaluated,affect.2⟩

/-- A diagnostic for the explanatory step of V.3. If passivity in this
scope requires some inadequate explanatory idea, no such passivity
is compatible with adequacy of every idea in that explanatory basis.
This does not derive the explanatory basis from resemblance,
representation, or clarity. -/
theorem v03EveryExplanatoryGroundAdequateRulesOutRequiredInadequacy
    (grounds : S.I.val.Idea → Prop)
    (allAdequate : ∀ i, grounds i → PartII.AdequateIdea S.N i) :
    ¬ ∃ i, grounds i ∧ S.MissingIntrinsicMark i := by
  rintro ⟨i,ground,missing⟩
  exact (S.adequateIffNoMissingIntrinsicMark i).mp (allAdequate i ground) missing

end EthicaPure.System
