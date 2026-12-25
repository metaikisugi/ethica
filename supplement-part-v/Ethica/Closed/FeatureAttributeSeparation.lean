import Ethica.Closed.AttributeScopedNatureAudit

namespace EthicaClosed.Audit
open EthicaPartI EthicaPartII EthicaPartII.Audit EthicaPartIII

theorem featureExistenceEdgeRespectsAssignedAttribute {c x : Nat}
    (nonDivine : c ≠ 0) (edge : featureBase.causes c (.existence x)) :
    occurrenceAttribute c = occurrenceAttribute x := by
  rcases (featureExistenceCauseIff c x).mp edge with root | finite
  · exact (nonDivine root).elim
  · have pred : c = occurrenceNext x := finite.2
    rw [pred]
    exact occurrenceNextPreservesAttribute finite.1

theorem featureOperationEdgeRespectsAssignedAttribute {c x : Nat} {o : Bool}
    (nonDivine : c ≠ 0) (edge : featureBase.causes c (.operation x o)) :
    occurrenceAttribute c = occurrenceAttribute x := by
  rcases edge with old | joint
  · rcases old with root | finite
    · exact (nonDivine root).elim
    · have pred : c = occurrenceNext x := finite.2
      rw [pred]
      exact occurrenceNextPreservesAttribute finite.1
  · have eq : c = x := joint.1.trans joint.2.1.symm
    rw [eq]

/-- The III.2 transfer fields now use the actual operation and
existence edges of this model, rather than independently empty
cross-determination predicates. -/
def featureAttributeDetermination : AttrDeterminationBridges featureEpisode where
  bodyDeterminesThinking b i := featureBase.causes b (.existence (featureEpisode.ideaMode i))
  thinkingDeterminesBody i b o := featureBase.causes (featureEpisode.ideaMode i) (.operation b o)
  b02AttributesDistinct _ _ ht he := by
    change _ = (2 : Nat) at ht
    change _ = (1 : Nat) at he
    exact fun eq => (by decide : (2 : Nat) ≠ 1) (ht.symm.trans (eq.trans he))
  b02CrossEffectWouldUseBodyAttribute g d a i hg body ga ext da edge := by
    have dest := occurrenceIdeaHasThoughtAttribute i
    have agrees := featureExistenceEdgeRespectsAssignedAttribute da.1 edge
    exact ⟨hg.1.1, _, rfl,dest.1,da.2.trans agrees⟩
  b02ReverseEffectWouldUseThoughtAttribute g d a i o hg ht origin edge := by
    obtain ⟨_,x,eq,owned⟩ := origin
    have e : (featureEpisode.ideaMode i) = x := EthicaTarget.existence.inj eq
    subst x
    have agrees := featureOperationEdgeRespectsAssignedAttribute owned.1 edge
    have dst : (d : Nat) ≠ (0 : Nat) := by
      rcases edge with normal | joint
      · rcases normal with root | pred
        · exact (owned.1 root).elim
        · have dx : (3 : Nat) ≤ (show Nat from d) := pred.1
          intro zero
          change (show Nat from d) = 0 at zero
          rw [zero] at dx
          exact (by decide : ¬ (3 : Nat) ≤ 0) dx
      · have eqd : d = (4 : Nat) := joint.2.1
        exact fun zero => (by decide : (0 : Nat) ≠ 4) (zero.symm.trans eqd)
    exact ⟨hg.1.1,_,rfl,dst,owned.2.trans agrees⟩

theorem featureNoCrossAttributeDetermination (b : Nat) (i : IdeaCoordinate) (o : Bool)
    (body : featureEpisode.Body b) :
    ¬ featureAttributeDetermination.bodyDeterminesThinking b i ∧
    ¬ featureAttributeDetermination.thinkingDeterminesBody i b o := by
  obtain ⟨_,_,a,_,_,isExt,bodyAttr,_⟩ := body
  have az : a = (1 : Nat) := isExt
  subst a
  have thought := occurrenceIdeaHasThoughtAttribute i
  constructor
  · intro edge
    exact (by decide : (1 : Nat) ≠ 2)
      (bodyAttr.2.trans ((featureExistenceEdgeRespectsAssignedAttribute bodyAttr.1 edge).trans thought.2.symm))
  · intro edge
    exact (by decide : (2 : Nat) ≠ 1)
      (thought.2.trans ((featureOperationEdgeRespectsAssignedAttribute thought.1 edge).trans bodyAttr.2.symm))

/-- Nonvacuity: the exact finite causes used in the perceptual model
still exist in both sectors; it is only the cross determinations
that are absent. -/
theorem featureParallelEdgesRemainActual :
    featureBase.causes (108 : Nat) (.operation (4 : Nat) false) ∧
    featureBase.causes (4 : Nat) (.existence (8 : Nat)) ∧
    featureBase.causes (223 : Nat) (.existence (219 : Nat)) ∧
    featureAffect.Acts (3 : Nat) (106 : Nat) ∧
    featureAffect.Suffers (3 : Nat) (5 : Nat) :=
  ⟨.inl (.inr ⟨by decide,rfl⟩),.inl (.inr ⟨by decide,rfl⟩),.inl (.inr ⟨by decide,rfl⟩),
   featureActualMindDerivesAnotherEssenceAndActs.2.2.2.2.2.2.2.2⟩

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.featureAttributeDetermination
#print axioms EthicaClosed.Audit.featureNoCrossAttributeDetermination
#print axioms EthicaClosed.Audit.featureParallelEdgesRemainActual
