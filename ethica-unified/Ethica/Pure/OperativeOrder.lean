import Ethica.Pure.DeterminateOperations

namespace EthicaPure
open EthicaPartI
variable (S : CoreModel)

/-- Same supply of determinate causes at each target, without assuming
that cases have the same label or that actual results are identical. -/
def SameOperativeProfile (w v : S.val.Case) : Prop :=
  ∀ c t, S.val.Given w c t ↔ S.val.Given v c t

def SameTargetSupport (w v : S.val.Case) : Prop :=
  ∀ t, (∃ c, S.val.Given w c t) ↔ (∃ c, S.val.Given v c t)

def SameObtainingProfile (w v : S.val.Case) : Prop :=
  ∀ t, S.val.obtains w t ↔ S.val.obtains v t

/-- The strongest invariant obtainable from A3 alone is at the
target level. It does not identify which individual causes operate. -/
theorem sameObtainingIffSameTargetSupport (w v : S.val.Case) :
    SameObtainingProfile S w v ↔ SameTargetSupport S w v := by
  constructor
  · intro same t
    exact ((obtainingIffSomeDeterminateCause S w t).symm.trans (same t)).trans
      (obtainingIffSomeDeterminateCause S v t)
  · intro same t
    exact ((obtainingIffSomeDeterminateCause S w t).trans (same t)).trans
      (obtainingIffSomeDeterminateCause S v t).symm

/-- I.29 after fixing the entire operative profile: same determination
of existence-as-effect and operation for any subject at both cases.
No extra identification with primitive ExistsIn is silently used. -/
theorem i29DeterminationsInvariantWithOperativeProfile (w v : S.val.Case)
    (same : SameOperativeProfile S w v) (x : S.val.Thing) :
    (S.val.obtains w (.existence x) ↔ S.val.obtains v (.existence x)) ∧
    ∀ o, S.val.DeterminateIn w x o ↔ S.val.DeterminateIn v x o := by
  have supports : SameTargetSupport S w v := by
    intro t
    exact ⟨fun ⟨c,h⟩ => ⟨c,(same c t).mp h⟩,
      fun ⟨c,h⟩ => ⟨c,(same c t).mpr h⟩⟩
  have invariant := (sameObtainingIffSameTargetSupport S w v).mpr supports
  exact ⟨invariant (.existence x),fun o => invariant (.operation x o)⟩

/-- The constructive content of the backward step in I.33 here:
an operation obtained in one case but not another changes the
operative profile, with an explicit individual witness. It does not
show that there can be only one profile or one divine nature. -/
theorem i33DifferentOperationRequiresDifferentOperativeInput
    (w v : S.val.Case) (x : S.val.Thing) (o : S.val.Operation)
    (inFirst : S.val.DeterminateIn w x o) (notSecond : ¬ S.val.DeterminateIn v x o) :
    ∃ c, S.val.Given w c (.operation x o) ∧ ¬ S.val.Given v c (.operation x o) := by
  obtain ⟨c,h⟩ := (obtainingIffSomeDeterminateCause S w (.operation x o)).mp inFirst
  exact ⟨c,h,fun active => notSecond (S.property.a3.1 v c (.operation x o) active)⟩

/-- The exact operation-only condition for I.29 in the shared A3
reading. Identity of the individual operative causes is stronger
than required; a shared order label is weaker and insufficient. -/
theorem i29OneOperationInvariantIffSameSupport
    (w v : S.val.Case) (x : S.val.Thing) (o : S.val.Operation) :
    (S.val.DeterminateIn w x o ↔ S.val.DeterminateIn v x o) ↔
      ((∃ c, S.val.Given w c (.operation x o)) ↔ (∃ d, S.val.Given v d (.operation x o))) := by
  have first := obtainingIffSomeDeterminateCause S w (.operation x o)
  have second := obtainingIffSomeDeterminateCause S v (.operation x o)
  exact ⟨fun invariant => first.symm.trans (invariant.trans second),
    fun support => first.trans (support.trans second.symm)⟩

end EthicaPure
