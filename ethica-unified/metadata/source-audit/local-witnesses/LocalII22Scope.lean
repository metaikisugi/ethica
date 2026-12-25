namespace EthicaOriginalLocal

inductive II22Idea where
  | primary | ofMind | ofAffection | ofPerceivedAffection
  deriving DecidableEq

inductive II22Target where
  | body | mind | affection | perceivedAffection
  deriving DecidableEq

def ii22Targets : II22Idea → II22Target
  | .primary => .body
  | .ofMind => .mind
  | .ofAffection => .affection
  | .ofPerceivedAffection => .perceivedAffection

def ii22United (i : II22Idea) (b : II22Target) : Prop := ii22Targets i = b

/-- false is the mind under discussion; true is another qualification. -/
def ii22DivineQuaMind (i : II22Idea) (mind : Bool) : Prop :=
  if mind then i = .ofPerceivedAffection else i ≠ .ofPerceivedAffection

def ii22Perceives (mind : Bool) (i : II22Idea) : Prop :=
  ii22DivineQuaMind i mind

/-- Preserve both unions of II.21, actual first-order perception,
    the real reflexive idea and the nonvacuous II.11c equivalence.
    Even the same union pattern for the reflexive affection does
    not assign its perception to the same finite mind. -/
theorem ii22ActualReflectionCouldBelongToAnotherMind :
    ii22United .primary .body ∧ ii22United .ofMind .mind ∧
    ii22United .ofAffection .affection ∧
    ii22United .ofPerceivedAffection .perceivedAffection ∧
    ii22Perceives false .ofAffection ∧
    ii22Perceives true .ofPerceivedAffection ∧
    (∀ i m, ii22DivineQuaMind i m ↔ ii22Perceives m i) ∧
    ¬ ii22Perceives false .ofPerceivedAffection := by
  exact ⟨rfl,rfl,rfl,rfl,II22Idea.noConfusion,rfl,fun _ _ => Iff.rfl,fun h => h rfl⟩

/-- Use the second scope identification once it has been shown for
    the same actual reflexive idea, not an arbitrary reflection. -/
theorem ii22SameScopePermitsSecondOrderPerception {I : Type}
    (divineQuaThisMind perceives : I → Prop) (reflected : I)
    (same : divineQuaThisMind reflected)
    (part : ∀ i, divineQuaThisMind i ↔ perceives i) :
    perceives reflected :=
  (part reflected).mp same

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii22ActualReflectionCouldBelongToAnotherMind
#print axioms EthicaOriginalLocal.ii22SameScopePermitsSecondOrderPerception
