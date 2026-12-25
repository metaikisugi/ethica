import Ethica.Pure.PriorityAndEssence
import Ethica.Pure.ExistenceExplanation

namespace EthicaPure

variable (S : SourceModel)

/-- Modal reading of 'from the sole necessity of its nature' in I.24:
every admissible intrinsic case includes the subject. This is not
modelled as operation of a causal event in any particular global case. -/
def IntrinsicallyNecessary (x : S.I.val.Thing) : Prop :=
  ∀ w, S.N.intrinsicCaseAdmissible w → S.N.intrinsicExists w x

/-- One named reading-specific correspondence, not a new source law. -/
def D1IntrinsicSound (x : S.I.val.Thing) : Prop :=
  S.I.val.SelfCause x → IntrinsicallyNecessary S x

/-- The useful D1 consequence cited in I.24: an intrinsically absent
case excludes essential existence on the explicit D1 reading.
Production by another alone does not supply the absent case. -/
theorem i24AbsentCaseExcludesEssentialExistence
    (x : S.I.val.Thing) (read : D1IntrinsicSound S x)
    (absent : ∃ w, S.N.intrinsicCaseAdmissible w ∧ ¬ S.N.intrinsicExists w x) :
    ¬ S.I.val.essenceInvolvesExistence x := by
  intro intrinsic
  obtain ⟨w,adm,notThere⟩ := absent
  exact notThere (read intrinsic w adm)

/-- Model-level independence test connecting A3 to I.24:
if the map from intrinsic cases makes an existent thing an obtained
effect, then a case in which no determinate cause operates witnesses
intrinsic absence. The representation of cases is explicitly required
and is not one of the axioms of Part I or II. -/
theorem i24AbsentIntrinsicWhenNoDeterminateCause
    (x : S.I.val.Thing) (w : S.N.IntrinsicCase) (u : S.I.val.Case)
    (adm : S.N.intrinsicCaseAdmissible w)
    (coordinate : S.N.intrinsicExists w x → S.I.val.obtains u (.existence x))
    (withdrawn : ¬ ∃ c, S.I.val.Given u c (.existence x)) :
    ∃ w, S.N.intrinsicCaseAdmissible w ∧ ¬ S.N.intrinsicExists w x :=
  ⟨w,adm,fun there => withdrawn
    ((obtainingIffSomeDeterminateCause S.I u (.existence x)).mp (coordinate there))⟩

/-- Transfer of the II.10 result to the D1 coordinate, sharing precisely
the same interpretation used for I.24. This neither assumes I.7
globally nor concludes that every substantial x is self-caused. -/
theorem ii10EssenceConstituentCannotBeSelfCausedUnderD1Reading
    (h x : S.I.val.Thing) (human : S.N.human h) (read : D1IntrinsicSound S x)
    (constituent : PartII.EssentialByDoubleDependence S.N x h) :
    ¬ S.I.val.SelfCause x :=
  i24AbsentCaseExcludesEssentialExistence S x read
    (ii10DoubleDependenceHasAbsentConstituentCase S h x human constituent)

end EthicaPure
