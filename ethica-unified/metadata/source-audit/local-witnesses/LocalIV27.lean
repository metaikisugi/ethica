namespace EthicaOriginalLocal

inductive IV27Aid where
  | first | alternative
  deriving DecidableEq

def iv27HasAid (obstruction : Bool) (aid : IV27Aid) : Prop :=
  aid = .alternative ∨ obstruction = false

/-- Either actually available rational aid suffices for this same
    understanding. This is not a comparison of the number of routes. -/
def iv27Understands (obstruction : Bool) : Prop :=
  ∃ aid, iv27HasAid obstruction aid

def iv27Contributes (aid : IV27Aid) : Prop :=
  ∀ w, iv27HasAid w aid → iv27Understands w

/-- Record the actual rational evaluation of the first aid and reliable
    knowledge of which aid is lost in the two compared histories. -/
def iv27CertainGood (aid : IV27Aid) : Prop := iv27Contributes aid
def iv27CertainBlocks (aid : IV27Aid) : Prop :=
  iv27HasAid false aid ∧ ¬ iv27HasAid true aid

/-- Grant both the cited positive result and the loss of one available
    rational aid; across the admitted alternatives no target understanding
    is lost. This does not reject a reading about losing one route. -/
theorem iv27ObstructionOfKnownAidNeedNotPreventUnderstanding :
    (∀ aid, iv27CertainGood aid → iv27Contributes aid) ∧
    iv27CertainGood .first ∧ iv27CertainBlocks .first ∧
    iv27Contributes .alternative ∧
    (∀ w, iv27Understands w) ∧
    ¬ (iv27Understands false ∧ ¬ iv27Understands true) := by
  have actual : ∀ w, iv27Understands w := fun _ => ⟨.alternative, .inl rfl⟩
  refine ⟨fun _ h => h,fun w h => ⟨.first,h⟩,
    ⟨.inr rfl,?_⟩,fun w h => ⟨.alternative,h⟩,actual,fun h => h.2 (actual true)⟩
  exact fun h => h.elim IV27Aid.noConfusion Bool.noConfusion

/-- The other necessary step is explicit: the same aid must be
    indispensable to the specified understanding under the obstruction. -/
theorem iv27BlockedIndispensableAidGivesActualLoss
    {AidPresent Before After : Prop} (initial : Before)
    (blocked : ¬ AidPresent) (needsAid : After → AidPresent) :
    Before ∧ ¬ After :=
  ⟨initial,fun h => blocked (needsAid h)⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iv27ObstructionOfKnownAidNeedNotPreventUnderstanding
#print axioms EthicaOriginalLocal.iv27BlockedIndispensableAidGivesActualLoss
