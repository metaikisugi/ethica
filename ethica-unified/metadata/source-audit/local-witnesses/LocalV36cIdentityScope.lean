namespace EthicaOriginalLocal

inductive V36cAct where | a | b
  deriving DecidableEq

/-- One and the same idea is allowed for both descriptions; the two
    readings nevertheless assign distinct acts. The opaque restriction
    and direction propositions cannot see the realizing acts. -/
def v36cIdea (_ : V36cAct) : Unit := ()
def v36cHumanReading (e : V36cAct) : Prop := e = .a
def v36cDivineReading (e : V36cAct) : Prop := e = .b
def v36cRestriction (_ _ : Unit) : Prop := True
def v36cDirection (_ : Unit) : Prop := True

theorem v36cDirectionAndSharedIdeaDoNotIdentifyRealizingActs :
    (∃ humanAct divineAct, v36cHumanReading humanAct ∧ v36cDivineReading divineAct ∧
      v36cIdea humanAct = v36cIdea divineAct ∧ v36cRestriction (v36cIdea humanAct) (v36cIdea divineAct) ∧
      (v36cRestriction (v36cIdea humanAct) (v36cIdea divineAct) → v36cDirection (v36cIdea humanAct)) ∧
      v36cDirection (v36cIdea humanAct)) ∧
    ¬ ∃ e, v36cHumanReading e ∧ v36cDivineReading e := by
  refine ⟨⟨.a,.b,rfl,rfl,rfl,trivial,fun _ => trivial,trivial⟩,?_⟩
  rintro ⟨e,a,b⟩
  exact V36cAct.noConfusion (a.symm.trans b)

/-- A same-act reading can be expressed without identifying the
    finite and infinite ideas: both projections use the same witness. -/
theorem v36cSameRestrictedActSuffices
    {Act Idea : Type} (human divine : Act → Idea → Prop)
    (finite infinite : Idea)
    (restriction : ∃ e, human e finite ∧ divine e infinite) :
    ∃ e, human e finite ∧ divine e infinite :=
  restriction

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v36cDirectionAndSharedIdeaDoNotIdentifyRealizingActs
#print axioms EthicaOriginalLocal.v36cSameRestrictedActSuffices
