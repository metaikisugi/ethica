namespace EthicaOriginalLocal

inductive II11Entity where
  | individual | directInfinite | constitutiveIdea | desire
  deriving DecidableEq

/-- Two intrinsic cases of one finite individual. The attribute's direct
    effect is the necessary represented object; it is not the ideational
    mode which constitutes that finite mind. -/
def ii11Exists (w : Bool) (x : II11Entity) : Prop :=
  x = .directInfinite ∨ w = true

def ii11Thinks (x : II11Entity) : Prop :=
  x = .constitutiveIdea ∨ x = .desire

def ii11InIndividual (x : II11Entity) (h : II11Entity) : Prop :=
  ii11Thinks x ∧ h = .individual

def ii11Prior (i d : II11Entity) : Prop :=
  i = .constitutiveIdea ∧ d = .desire

def ii11Represents (i x : II11Entity) : Prop :=
  i = .constitutiveIdea ∧ x = .directInfinite

def ii11InfiniteNatureEffect (x : II11Entity) : Prop :=
  x = .directInfinite

/-- Grants the direct infinite effect's necessity, actual singular mind,
    actual first idea, other actual thinking mode in that same individual,
    the existence-ideatum condition, and even two-way intrinsic
    dependence between mind and its constitutive idea. The cited target-to-
    actuality direction does not supply target-to-mind necessity. -/
theorem ii11NecessaryObjectNeedNotMakeItsFiniteMindNecessary :
    ii11Exists true .individual ∧ ¬ ii11Exists false .individual ∧
    ii11Exists true .constitutiveIdea ∧ ii11Exists true .desire ∧
    ii11InIndividual .constitutiveIdea .individual ∧ ii11InIndividual .desire .individual ∧
    ii11Prior .constitutiveIdea .desire ∧
    ii11Represents .constitutiveIdea .directInfinite ∧
    (∀ w x, ii11InfiniteNatureEffect x → ii11Exists w x) ∧
    (∀ w i x, ii11Represents i x → ii11Exists w i → ii11Exists w x) ∧
    (∀ w, ii11Exists w .constitutiveIdea ↔ ii11Exists w .individual) ∧
    ¬ ii11Exists false .constitutiveIdea := by
  have absent : ¬ ii11Exists false .individual :=
    fun h => h.elim II11Entity.noConfusion Bool.noConfusion
  refine ⟨.inr rfl,absent,.inr rfl,.inr rfl,⟨.inl rfl,rfl⟩,⟨.inr rfl,rfl⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,fun _ _ h => .inl h,fun _ _ _ h _ => .inl h.2,?_,?_⟩
  · intro w
    constructor <;> intro h <;> exact .inr (h.elim II11Entity.noConfusion id)
  · exact fun h => h.elim II11Entity.noConfusion Bool.noConfusion

theorem ii11WithNecessaryObjectToConstitutiveIdea
    {W : Type} (obj idea mind : W → Prop)
    (sameConstitution : ∀ w, idea w → mind w)
    (transfer : ∀ w, obj w → idea w) (necessaryObj : ∀ w, obj w) :
    ∀ w, mind w := fun w => sameConstitution w (transfer w (necessaryObj w))

inductive II12Idea where
  | primary | sameIdeatum | event
  deriving DecidableEq

inductive II12Object where
  | principal | eventOfPrincipal
  deriving DecidableEq

def ii12Object : II12Idea → II12Object
  | .primary | .sameIdeatum => .principal
  | .event => .eventOfPrincipal

def ii12QuaIdea (occurrence base : II12Idea) : Prop :=
  occurrence = .event ∧ base = .sameIdeatum

def ii12IsPrimary (j : II12Idea) : Prop := j = .primary

def ii12QuaMind (i : II12Idea) : Prop :=
  i = .primary ∨ ∃ j, ii12IsPrimary j ∧ ii12QuaIdea i j

def ii12Perceives := ii12QuaMind

/-- Same denotation for two actual ideas is not sameness of token.
    The actual occurrence is represented, and II.11c's qua-mind
    equivalence holds for every idea (including actual nonempty perception). -/
theorem ii12SameObjectAloneNeedNotFixTheMindScope :
    ii12IsPrimary .primary ∧
    ii12Object .primary = ii12Object .sameIdeatum ∧
    II12Idea.primary ≠ II12Idea.sameIdeatum ∧
    ii12Object .event = .eventOfPrincipal ∧
    ii12QuaIdea .event .sameIdeatum ∧
    ii12Perceives .primary ∧
    (∀ i, ii12QuaMind i ↔ ii12Perceives i) ∧
    ¬ ∃ i, ii12Object i = .eventOfPrincipal ∧ ii12Perceives i := by
  refine ⟨rfl,rfl,by decide,rfl,⟨rfl,rfl⟩,.inl rfl,fun _ => Iff.rfl,?_⟩
  rintro ⟨i,target,seen⟩
  rcases seen with isPrimary | ⟨j,primary,_,same⟩
  · cases isPrimary
    exact II12Object.noConfusion target
  · exact II12Idea.noConfusion (primary.symm.trans same)

/-- Strong II.9c already specifies the selected constitutive token.
    Reusing II.11c then requires no injectivity of ideata. -/
theorem ii12SameConstitutiveTokenSuffices {I : Type}
    (eventFor : I → Prop) (quaIdea : I → I → Prop)
    (quaMind perceives : I → Prop) (j : I)
    (sameScope : ∀ i, quaIdea i j → quaMind i)
    (ii09c : ∃ i, eventFor i ∧ quaIdea i j)
    (ii11c : ∀ i, quaMind i ↔ perceives i) :
    ∃ i, eventFor i ∧ perceives i := by
  obtain ⟨i,target,qualifies⟩ := ii09c
  exact ⟨i,target,(ii11c i).mp (sameScope i qualifies)⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii11NecessaryObjectNeedNotMakeItsFiniteMindNecessary
#print axioms EthicaOriginalLocal.ii11WithNecessaryObjectToConstitutiveIdea
#print axioms EthicaOriginalLocal.ii12SameObjectAloneNeedNotFixTheMindScope
#print axioms EthicaOriginalLocal.ii12SameConstitutiveTokenSuffices
