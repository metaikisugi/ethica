namespace EthicaOriginalLocal

/-- Time false is joint learning; time true is cueing.
    Each of the two separate bodily traces is genuine at learning. -/
def ii18TraceActive (later source : Bool) : Prop :=
  later = false ∨ source = false

def ii18Imagines (later source : Bool) : Prop :=
  ii18TraceActive later source

/-- The replay of this bodily component is exact, with the same
    ongoing disposition and actual presentation. It need not be
    the replay of the other component of the original situation. -/
theorem ii18ExactCueReplayNeedNotReactivateWholeJointEpisode :
    (∀ source, ii18TraceActive false source ∧ ii18Imagines false source) ∧
    (ii18TraceActive true false ↔ ii18TraceActive false false) ∧
    ii18Imagines true false ∧ ¬ ii18Imagines true true := by
  exact ⟨fun _ => ⟨.inl rfl,.inl rfl⟩,⟨fun _ => .inl rfl,fun _ => .inr rfl⟩,
    .inr rfl,fun h => h.elim Bool.noConfusion Bool.noConfusion⟩

/-- A replay known to preserve the whole joint disposition
    is strictly stronger than reproducing one component. -/
theorem ii18JointDispositionReplaySuffices {C : Type}
    (initial later image : C → Prop)
    (wholeReplay : ∀ c, initial c → later c)
    (percept : ∀ c, later c → image c)
    (other : C) (inJoint : initial other) : image other :=
  percept other (wholeReplay other inJoint)

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii18ExactCueReplayNeedNotReactivateWholeJointEpisode
#print axioms EthicaOriginalLocal.ii18JointDispositionReplaySuffices
