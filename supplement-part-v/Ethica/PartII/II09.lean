import Ethica.PartII.II08

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M)

def OperativeIdeaState (w : M.Case) :=
  { z : M.Idea × M.Operation //
      ActualSingularIdea z.1 ∧ M.DeterminateIn w (N.ideaMode z.1) z.2 }

def FormalIdeaPredecessor (w : M.Case) (p x : OperativeIdeaState N w) : Prop :=
  N.ideaMode p.val.1 ≠ N.ideaMode x.val.1 ∧
    M.causes (N.ideaMode p.val.1) (.existence (N.ideaMode x.val.1)) ∧
    M.determinesThis (N.ideaMode p.val.1) (N.ideaMode x.val.1) x.val.2

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

/-- Transport one I.28 predecessor back from a *formal mode* to the
    type of idea-bearers. The ideatum is not used as the causal node. -/
theorem II09OneStep (B : FiniteIdeaBridges T.val.val) (w : S.val.val.Case)
    (hw : S.val.val.isCase w) (z : OperativeIdeaState T.val.val w) :
    ∃ p, FormalIdeaPredecessor T.val.val w p z := by
  let mode : S.val.val.FiniteOperativeState w :=
    ⟨(T.val.val.ideaMode z.val.1,z.val.2),
      B.b09ActualSingularIdeaHasFiniteFormalMode z.val.1 z.property.1,z.property.2⟩
  obtain ⟨p,ne,cause,acts⟩ := EthicaPartI.Extended.I28FinitePredecessor S w hw mode
  obtain ⟨j,hj,same⟩ :=
    B.b09PriorFiniteThoughtStateHasIdeaBearer w z.val.1 z.val.2 p z.property.1 cause acts
  refine ⟨⟨(j,p.val.2),hj,?_⟩,?_⟩
  · exact same.symm ▸ p.property.2
  · change T.val.val.ideaMode j ≠ T.val.val.ideaMode z.val.1 ∧
        S.val.val.causes (T.val.val.ideaMode j) (.existence (T.val.val.ideaMode z.val.1)) ∧
        S.val.val.determinesThis (T.val.val.ideaMode j) (T.val.val.ideaMode z.val.1) z.val.2
    rw [same]
    exact ⟨ne,cause,acts⟩

/-- The formal-mode chain exists under the two transport assumptions.
    It does not assert that its nodes' *represented objects* are
    ordered by that same edge without separately using II.7. -/
theorem II09FormalModeChain (B : FiniteIdeaBridges T.val.val)
    (w : S.val.val.Case) (hw : S.val.val.isCase w)
    (z : OperativeIdeaState T.val.val w) :
    ∃ seq : Nat → OperativeIdeaState T.val.val w,
      seq 0 = z ∧ ∀ k, FormalIdeaPredecessor T.val.val w (seq (k+1)) (seq k) := by
  classical
  let step (p : OperativeIdeaState T.val.val w) := Classical.choose (II09OneStep S T B w hw p)
  let seq : Nat → OperativeIdeaState T.val.val w := Nat.rec z (fun _ p => step p)
  exact ⟨seq,rfl,fun k => Classical.choose_spec (II09OneStep S T B w hw (seq k))⟩

end Extended
end EthicaPartII
#print axioms EthicaPartII.Extended.II09FormalModeChain
