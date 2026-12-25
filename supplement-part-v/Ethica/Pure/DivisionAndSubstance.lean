import Ethica.Pure.IntrinsicNecessity

namespace EthicaPure
open EthicaPartI
variable (S : CoreModel)

/-- A split with a constitutive component differs from a bare
mereological split: the former makes the whole conceptually depend
on a distinct component. D3 alone then excludes it, even if the
component is not itself substantial. -/
theorem i12NoDivisionWithConceptuallyNecessaryComponent (s p q : S.val.Thing)
    (substance : S.val.Substance s) (split : S.val.TwoPartDivision s p q)
    (constitutive : S.val.through s p ∨ S.val.through s q) : False := by
  have noForeign := (S.property.d3 s).mp substance.2
  rcases constitutive with h | h
  · exact noForeign ⟨p,split.1,h⟩
  · exact noForeign ⟨q,split.2.1,h⟩

/-- Restate the added I.12 reductio as an actually checked use of D3:
when a true attribute-conception presents a division whose component
is indispensable to conception, that division is impossible.
Unrealized conceptions or merely spatial parts are not excluded. -/
theorem i12NoTrueConceivedConstitutiveSplit (s : S.val.Thing) (a : S.val.Attribute)
    (substance : S.val.Substance s)
    (interpret : S.val.AttributeDivisibleInTrueConception a s →
      ∃ p q, S.val.TwoPartDivision s p q ∧
        (S.val.through s p ∨ S.val.through s q)) :
    ¬ S.val.AttributeDivisibleInTrueConception a s := by
  intro conception
  obtain ⟨p,q,split,depends⟩ := interpret conception
  exact i12NoDivisionWithConceptuallyNecessaryComponent S s p q substance split depends

/-- I.13: use the same component impossibility, or the impossibility
of absence at an admissible case. The latter conclusion follows from
necessity, not from calling geometrical components non-retaining.
No premise is installed identifying division with either alternative. -/
theorem i13ExcludesConstitutiveOrCessationSplit (g p q : S.val.Thing)
    (god : S.val.God g) (necessary : S.val.ExistsNecessarily g)
    (split : S.val.TwoPartDivision g p q)
    (effect : (S.val.through g p ∨ S.val.through g q) ∨
      ∃ w, S.val.isCase w ∧ ¬ S.val.existsIn w g) : False := by
  rcases effect with dep | ⟨w,caseOk,absent⟩
  · exact i12NoDivisionWithConceptuallyNecessaryComponent S g p q god.1 split dep
  · exact absent (necessary w caseOk)

/-- I.14's D6 step as the exact remaining intersection test. Even
if the affirmative attribute is obtained through another proof,
that does not turn shared attribute into a numerical identity. -/
theorem i14PositiveAttributeMakesSeparationImpossibleForDisjointBearers
    (g s : S.val.Thing) (god : S.val.God g) (a : S.val.Attribute)
    (positive : S.val.expressesEssenceWithoutNegation a)
    (owned : S.val.AttributeOf a s) : ¬ S.val.DisjointAttributes g s :=
  fun disjoint => disjoint ⟨a,god.2.2.1 a positive,owned⟩

/-- I.14's necessary condition for another actual substance, stated
without declaring I.5 globally: one actual counterexample to
uniqueness with a known affirmative attribute necessarily refutes
the registered I.5 statement. -/
theorem i14RivalWithAffirmativeAttributeRefutesI05 (g s : S.val.Thing)
    (god : S.val.God g) (gActual : S.val.Exists g)
    (substance : S.val.Substance s) (sActual : S.val.Exists s) (different : g ≠ s)
    (a : S.val.Attribute) (positive : S.val.expressesEssenceWithoutNegation a)
    (owned : S.val.AttributeOf a s) : ¬ S.val.I05Statement := by
  intro i05
  apply i14PositiveAttributeMakesSeparationImpossibleForDisjointBearers S g s god a positive owned
  rintro ⟨a,ga,sa⟩
  exact different (i05 g s a gActual sActual god.1 substance ga sa)

end EthicaPure
