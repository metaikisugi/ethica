import Ethica.I23Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- D1 identifies intrinsic existence with self-cause, but does not
    by definition make self-cause and production incompatible. -/
theorem I24 : S.val.val.I24Statement := by
  intro g x _ distinct produced essence
  have substance := S.property.b24SelfCausedThingIsSubstantial x essence
  exact I06cMainRepaired S x g substance distinct.symm produced

end EthicaPartI.Extended


namespace EthicaPartI.Audit

/-- Restrict the classification premise to the very objects in I.24.
    Once I.6c is granted this restriction is logically equivalent to
    I.24, not independent support for the conclusion. -/
theorem i24EquivalentToProducedClassification (M : EthicaPartI)
    (noForeignProduction : M.I06cStatement) :
    M.I24Statement ↔
      ∀ g x, M.God g → x ≠ g → M.produces g x → M.SelfCause x → M.Substance x := by
  constructor
  · intro i24 g x god ne produced self
    exact (i24 g x god ne produced self).elim
  · intro classify g x god ne produced self
    exact noForeignProduction x g (classify g x god ne produced self) ne.symm produced

end EthicaPartI.Audit
