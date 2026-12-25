namespace EthicaOriginalLocal

inductive II17Stance where
  | affirms | neutral | excludes
  deriving DecidableEq

/-- The same actual episode is perceived and carries both causal
    participations at each time. The stance toward the external
    body's presence is not itself a cause-participation mark. -/
def ii17ActualAffection (_ : Nat) : Prop := True
def ii17PerceivedAffection (_ : Nat) : Prop := True
def ii17InvolvesOwn (_ : Nat) : Prop := True
def ii17InvolvesExternal (_ : Nat) : Prop := True
def ii17ExternalActuallyExists (_ : Nat) : Prop := True
def ii17StanceAt (t : Nat) : II17Stance :=
  if t = 0 then .affirms else if t = 1 then .neutral else .excludes

def ii17Block (t : Nat) : Prop := ii17StanceAt t = .excludes
def ii17PresentAsHere (t : Nat) : Prop := ii17StanceAt t = .affirms

/-- The image is positive at first and a bodily exclusion later
    appears, but in the unblocked interval there can be a neutral
    understanding of the same actually present external cause. -/
theorem ii17NoExclusionNeedNotAffirmPresence :
    (∀ t, ii17ActualAffection t ∧ ii17PerceivedAffection t ∧
      ii17InvolvesOwn t ∧ ii17InvolvesExternal t ∧ ii17ExternalActuallyExists t) ∧
    ii17PresentAsHere 0 ∧ ¬ ii17Block 0 ∧ ¬ ii17Block 1 ∧
    ¬ ii17PresentAsHere 1 ∧ ii17Block 2 := by
  refine ⟨fun _ => ⟨trivial,trivial,trivial,trivial,trivial⟩,rfl,?_,?_,?_,rfl⟩
  all_goals exact II17Stance.noConfusion

/-- Once the same idea's two presentations are exhaustive,
    absence of exclusion does suffice, without asserting external reality. -/
theorem ii17FromExhaustivePresenceDichotomy
    (Affirms Excludes : Prop) (cases : Affirms ∨ Excludes)
    (none : ¬ Excludes) : Affirms := cases.resolve_right none

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii17NoExclusionNeedNotAffirmPresence
#print axioms EthicaOriginalLocal.ii17FromExhaustivePresenceDichotomy
