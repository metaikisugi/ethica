namespace EthicaOriginalLocal

inductive III09Content where
  | selfPresent | actualEffort
  deriving DecidableEq

inductive III09Perspective where
  | clear | confused
  deriving DecidableEq

def iii09Essence : III09Content := .actualEffort
def iii09Conatus : III09Content := .actualEffort

/-- Both contributing perspectives actually belong to this mind. The
    awareness relation records what is recognized, not adequate explanation. -/
def iii09Constitutes (_ : III09Perspective) : Prop := True
def iii09BodilyIdea (p : III09Perspective) : Prop := p = .confused
def iii09Recognizes (p : III09Perspective) (q : III09Content) : Prop :=
  iii09BodilyIdea p ∧ q = .selfPresent
def iii09Perseveres (_ : III09Perspective) (_ : Nat) : Prop := True

/-- CNR 3798–3805. Retain the two actual perspectives, indefinite
    perseverance, real perception through a bodily idea, and identity of
    the actual essence with the conatus. Identification at the object
    level alone does not make that aspect itself an object of awareness. -/
theorem iii09BodilySelfAwarenessNeedNotRecognizeEffort :
    iii09Essence = iii09Conatus ∧
    iii09Constitutes .clear ∧ iii09Constitutes .confused ∧
    (∀ p t, iii09Constitutes p → iii09Perseveres p t) ∧
    (∀ p, iii09Recognizes p .selfPresent ↔ iii09BodilyIdea p) ∧
    (∃ p, iii09BodilyIdea p ∧ iii09Recognizes p .selfPresent) ∧
    (∀ p, ¬ iii09Recognizes p iii09Conatus) := by
  refine ⟨rfl,trivial,trivial,fun _ _ _ => trivial,
    fun _ => ⟨And.left,fun h => ⟨h,rfl⟩⟩,⟨.confused,rfl,rfl,rfl⟩,?_⟩
  intro _ h
  exact III09Content.noConfusion h.2

theorem iii09AwarenessOfActualEssenceTransfers
    {Content : Type} (aware : Content → Prop) {essence effort : Content}
    (identity : essence = effort) (recognizes : aware essence) : aware effort :=
  identity ▸ recognizes

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iii09BodilySelfAwarenessNeedNotRecognizeEffort
#print axioms EthicaOriginalLocal.iii09AwarenessOfActualEssenceTransfers
