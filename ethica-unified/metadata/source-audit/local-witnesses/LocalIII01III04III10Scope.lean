namespace EthicaOriginalLocal

def iii01AdequateInSubject (i : Bool) : Prop := i = true
def iii01AdequateInDivineScope (i widen : Bool) : Prop := i = true ∨ widen = true
def iii01FormalResult (i e : Bool) : Prop := e = i
def iii01MentalRealization (i e : Bool) : Prop := e = i
def iii01SubjectSuffices (e : Bool) : Prop := e = false

/-- An effect actually exists in each scope. Fix the exact same scope
    for the adequacy of the idea, but vary adequacy of the cause of
    the realized token. No scope-of-causal-realization rule is assumed. -/
theorem iii01ScopeOfIdeaDoesNotFixScopeOfItsEffect :
    (∀ i, iii01AdequateInSubject i ↔ iii01AdequateInDivineScope i false) ∧
    iii01AdequateInDivineScope false true ∧
    (∀ i, ∃ e, iii01FormalResult i e ∧ iii01MentalRealization i e) ∧
    iii01AdequateInSubject true ∧ iii01MentalRealization true true ∧
    ¬ iii01SubjectSuffices true ∧
    ¬ iii01AdequateInSubject false ∧ iii01MentalRealization false false ∧
    iii01SubjectSuffices false :=
  ⟨fun _ => ⟨Or.inl,fun h => h.elim id Bool.noConfusion⟩,.inr rfl,
    fun i => ⟨i,rfl,rfl⟩,rfl,rfl,Bool.noConfusion,Bool.noConfusion,rfl,rfl⟩

inductive III04Stage where
  | poised | triggered | absent
  deriving DecidableEq

def iii04Within (s : III04Stage) : Prop := s = .poised ∨ s = .triggered
def iii04Transition : III04Stage → III04Stage → Prop
  | .poised, .triggered => True
  | .triggered, .absent => True
  | _, _ => False

theorem iii04SameTimeAffirmationDoesNotConstrainEveryEvolution :
    (∀ s, iii04Within s → s ≠ .absent) ∧
    iii04Within .poised ∧ iii04Within .triggered ∧
    iii04Transition .poised .triggered ∧ iii04Transition .triggered .absent ∧
    ¬ iii04Within .absent := by
  refine ⟨?_,.inl rfl,.inr rfl,trivial,trivial,?_⟩
  · rintro s (rfl|rfl) <;> exact III04Stage.noConfusion
  · rintro (h|h) <;> cases h

inductive III10Content where
  | affirmationPresent | negationElsewhere
  deriving DecidableEq

def iii10BelongsToCurrentMind (_ : III10Content) : Prop := True
def iii10NegatesCurrentExistence (_ : III10Content) : Prop := False
def iii10NegatesElsewhere (i : III10Content) : Prop := i = .negationElsewhere
def iii10OffersCurrentConstitutiveAffirmation (i : III10Content) : Prop :=
  i = .affirmationPresent

theorem iii10NegationElsewhereDoesNotDisplaceConstitutiveAffirmation :
    iii10BelongsToCurrentMind .affirmationPresent ∧
    iii10OffersCurrentConstitutiveAffirmation .affirmationPresent ∧
    iii10BelongsToCurrentMind .negationElsewhere ∧ iii10NegatesElsewhere .negationElsewhere ∧
    ¬ iii10NegatesCurrentExistence .negationElsewhere :=
  ⟨trivial,rfl,trivial,rfl,id⟩

end EthicaOriginalLocal
#print axioms EthicaOriginalLocal.iii01ScopeOfIdeaDoesNotFixScopeOfItsEffect
#print axioms EthicaOriginalLocal.iii04SameTimeAffirmationDoesNotConstrainEveryEvolution
#print axioms EthicaOriginalLocal.iii10NegationElsewhereDoesNotDisplaceConstitutiveAffirmation

namespace EthicaOriginalLocal
inductive III10MindState where
  | constitutive | aboutDestroyer | falseCurrentJudgment
  deriving DecidableEq
def iii10Located (i : III10MindState) : Prop := i ≠ .aboutDestroyer
def iii10Affirms (i : III10MindState) : Prop := i = .constitutive
def iii10Denies (i : III10MindState) : Prop := i = .falseCurrentJudgment

/-- Representation of an actual destroyer and a finite false modal
    judgement are different. The source-step banning the first does
    not ban the second unless their relationship is supplied. -/
theorem iii10DestroyerExclusionNeedNotBanDenialToken :
    iii10Located .constitutive ∧ iii10Affirms .constitutive ∧
    ¬ iii10Located .aboutDestroyer ∧
    iii10Located .falseCurrentJudgment ∧ iii10Denies .falseCurrentJudgment :=
  ⟨III10MindState.noConfusion,rfl,fun a => a rfl,III10MindState.noConfusion,rfl⟩

end EthicaOriginalLocal
#print axioms EthicaOriginalLocal.iii10DestroyerExclusionNeedNotBanDenialToken
