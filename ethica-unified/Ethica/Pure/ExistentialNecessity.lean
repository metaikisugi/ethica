import Ethica.Pure.ExistenceExplanation

namespace EthicaPure
open EthicaPartI
variable (S : CoreModel)

/-- The exact consequence of A7 for an essence involving existence:
nonexistence cannot be conceived on this reading. It does not yet
quantify over the independently registered admissible cases. -/
theorem i11InconceivableAbsenceFromEssentialExistence
    (g : S.val.Thing) (intrinsic : S.val.essenceInvolvesExistence g) :
    ¬ S.val.conceivableNonexistence g :=
  fun conceive => S.property.a7 g conceive intrinsic

/-- Once I.7 is granted for the candidate, the missing case-to-
conceivability bridge is equivalent to the desired case necessity,
rather than independent evidence for it. -/
theorem i11MissingCaseBridgeEquivalentToNecessityUnderI07
    (g : S.val.Thing) (divine : S.val.God g)
    (essential : S.val.I07Statement) :
    (∀ w, S.val.isCase w → ¬ S.val.existsIn w g → S.val.conceivableNonexistence g) ↔
      S.val.ExistsNecessarily g := by
  have noConception := i11InconceivableAbsenceFromEssentialExistence S g
    (essential g divine.1)
  constructor
  · intro read w hw
    exact Classical.byContradiction (fun notIn => noConception (read w hw notIn))
  · intro necessity w hw notIn
    exact False.elim (notIn (necessity w hw))

end EthicaPure
