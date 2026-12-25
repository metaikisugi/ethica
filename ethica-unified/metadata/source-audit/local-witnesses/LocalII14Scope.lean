namespace EthicaOriginalLocal

/-- Same body at two different ranges of availability: two ways
    to be affected and act on another body, then three. -/
def ii14BodyMode (broad : Bool) (e : Fin 3) : Prop :=
  e.val < (if broad then 3 else 2)

def ii14PerceptOf (e : Fin 3) : Fin 2 :=
  if e.val = 0 then ⟨0,by decide⟩ else ⟨1,by decide⟩

def ii14Perceives (broad : Bool) (i : Fin 2) : Prop :=
  ∃ e, ii14BodyMode broad e ∧ ii14PerceptOf e = i

/-- II.12 assures an actual idea for each associated event, not
    injectivity of the assignment. The event counts really differ;
    the distinct percept repertoires are identical and nonempty. -/
theorem ii14MoreBodilyModesCanLeaveTheSamePercepts :
    (∀ e, ii14BodyMode false e → ii14BodyMode true e) ∧
    (∃ e, ii14BodyMode true e ∧ ¬ ii14BodyMode false e) ∧
    (∀ b e, ii14BodyMode b e → ∃ i, ii14Perceives b i ∧ ii14PerceptOf e = i) ∧
    (∀ i, ii14Perceives false i ∧ ii14Perceives true i) := by
  refine ⟨?_,⟨⟨2,by decide⟩,(by decide : 2 < 3),(by decide : ¬ 2 < 2)⟩,
    fun b e h => ⟨ii14PerceptOf e,⟨e,h,rfl⟩,rfl⟩,?_⟩
  · intro e h
    exact Nat.lt_of_lt_of_le h (by decide : 2 ≤ 3)
  · intro i
    have small : ii14Perceives false i := by
      refine ⟨⟨i.val,Nat.lt_trans i.isLt (by decide : 2 < 3)⟩,i.isLt,?_⟩
      apply Fin.ext
      unfold ii14PerceptOf
      split
      · next zero => exact zero.symm
      · next nonzero =>
        change 1 = i.val
        change i.val ≠ 0 at nonzero
        have hi := i.isLt
        omega
    obtain ⟨e,h,eq⟩ := small
    exact ⟨⟨e,h,eq⟩,⟨e,Nat.lt_of_lt_of_le h (by decide : 2 ≤ 3),eq⟩⟩

/-- A strong reading that individuates the new perception
    by the new event and retains preceding interpretations. -/
theorem ii14NovelPerceptGivesStrictRepertoireExpansion
    {E I : Type} (small large : E → Prop) (representation : E → I)
    (keeps : ∀ e, small e → large e)
    (injective : ∀ e f, representation e = representation f → e = f)
    (newEvent : ∃ e, large e ∧ ¬ small e) :
    (∀ i, (∃ e, small e ∧ representation e = i) → ∃ e, large e ∧ representation e = i) ∧
    ∃ i, (∃ e, large e ∧ representation e = i) ∧ ¬ (∃ e, small e ∧ representation e = i) := by
  refine ⟨?_,?_⟩
  · rintro i ⟨e,h,eq⟩
    exact ⟨e,keeps e h,eq⟩
  · obtain ⟨e,h,hn⟩ := newEvent
    refine ⟨representation e,⟨e,h,rfl⟩,?_⟩
    rintro ⟨f,hf,eq⟩
    exact hn ((injective f e eq) ▸ hf)

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii14MoreBodilyModesCanLeaveTheSamePercepts
#print axioms EthicaOriginalLocal.ii14NovelPerceptGivesStrictRepertoireExpansion
