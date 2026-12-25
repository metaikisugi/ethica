import Ethica.I11Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- CNR 328–334, validated downstream by I.11. Distinct attributes
    each conceived independently do not force distinct bearers. -/
theorem I10sTwoSelfConceivedAttributesOnOneActualBearer :
    ∃ g, S.val.val.God g ∧ S.val.val.Exists g ∧
      ∃ a b, a ≠ b ∧ S.val.val.AttributeOf a g ∧ S.val.val.AttributeOf b g ∧
        S.val.val.AttributeSelfConceived a ∧ S.val.val.AttributeSelfConceived b := by
  obtain ⟨g,hg,actual⟩ := I11 S
  obtain ⟨f,inj,has⟩ := hg.2.1
  exact ⟨g,hg,actual S.val.val.actualCase S.property.b13ActualCaseAdmissible,
    f 0,f 1,fun eq => (by decide : (0 : Nat) ≠ 1) (inj 0 1 eq),
    has 0,has 1,I10 S g (f 0) hg.1 (has 0),I10 S g (f 1) hg.1 (has 1)⟩

end EthicaPartI.Extended

#print axioms EthicaPartI.Extended.I10sTwoSelfConceivedAttributesOnOneActualBearer
