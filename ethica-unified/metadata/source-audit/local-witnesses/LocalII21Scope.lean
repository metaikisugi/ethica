namespace EthicaOriginalLocal

inductive II21Level where
  | body | mind | reflectedMind | bodilyEvent | affectionIdea
  deriving DecidableEq

def ii21Represents (i x : II21Level) : Prop :=
  (i = .mind ∧ x = .body) ∨
  (i = .reflectedMind ∧ x = .mind) ∨
  (i = .affectionIdea ∧ x = .bodilyEvent)

def ii21Union (i x : II21Level) : Prop := i = .mind ∧ x = .body

def ii21BodyOccurrence (event : II21Level) : Prop := event = .bodilyEvent
def ii21Perceives (i : II21Level) : Prop := i = .affectionIdea

/-- The single actual body event is perceived, and the first union is
    real, yet a same-shaped representational relation is not by itself
    a universal rule for union. Main proof only, not the stronger scholium. -/
theorem ii21FirstUnionDoesNotForceUnionAtReflexiveLevel :
    ii21Represents .mind .body ∧ ii21Union .mind .body ∧
    ii21Represents .reflectedMind .mind ∧
    (∀ e, ii21BodyOccurrence e → ∃ i, ii21Represents i e ∧ ii21Perceives i) ∧
    ¬ ii21Union .reflectedMind .mind :=
  ⟨.inl ⟨rfl,rfl⟩,⟨rfl,rfl⟩,.inr (.inl ⟨rfl,rfl⟩),
    fun _ occurrence => ⟨.affectionIdea,.inr (.inr ⟨rfl,occurrence⟩),rfl⟩,
    fun h => II21Level.noConfusion h.1⟩

theorem ii21UniversalRuleOfUnionTransfersToSameReflectedObject
    {T : Type} (represents united : T → T → Prop)
    (criterion : ∀ i x, represents i x → united i x)
    (r m : T) (reflects : represents r m) : united r m :=
  criterion r m reflects

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii21FirstUnionDoesNotForceUnionAtReflexiveLevel
#print axioms EthicaOriginalLocal.ii21UniversalRuleOfUnionTransfersToSameReflectedObject
