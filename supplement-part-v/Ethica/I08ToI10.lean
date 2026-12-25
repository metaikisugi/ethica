import Ethica.I05I06Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- I.8: I.7 is used for both the substance and the possible limiter,
    not just announced before the reductio. -/
theorem I08 : S.val.val.I08Statement := by
  intro x sx
  have hx := S.property.b08SubstantialEssenceIsActual x sx (I07 S x sx)
  refine ⟨hx,?_⟩
  rintro k ⟨y,ne,kind,limits⟩
  have sy := S.property.b08SameKindLimiterIsSubstantial k x y sx ne kind limits
  have hy := S.property.b08SubstantialEssenceIsActual y sy (I07 S y sy)
  obtain ⟨a,ax,ay⟩ := S.property.b08SameKindLimiterSharesAttribute k x y sx sy ne kind limits
  exact ne (I05 S y x a hy hx sy sx ay ax)

/-- I.9, strict cardinal reading; D4 defines which attributes are
    counted but supplies no order comparison with reality. -/
theorem I09 : S.val.val.I09Statement := by
  intro x y more
  have notReverse : ¬ S.val.val.AttrInjection x y :=
    fun inc => S.property.b09RealityRespectsAttributeEmbedding x y inc more
  exact ⟨(S.property.b09CardinalComparison x y).resolve_left notReverse,notReverse⟩

theorem I10 : S.val.val.I10Statement := by
  intro x a hx ha
  rintro ⟨b,ne,needs⟩
  exact ((Core.D3 S.val x).mp hx.2)
    (S.property.b10AttributeDependenceDescends x a b hx ha ne needs)

end EthicaPartI.Extended

namespace EthicaPartI.Audit

/-- The substantive monotonicity bridge follows back from I.9; given
    cardinal comparability it is equivalent to the proposition. -/
theorem i09ImpliesRealityRespectsEmbedding (M : EthicaPartI) (p : M.I09Statement) :
    ∀ x y, M.AttrInjection x y → ¬ M.moreReality x y :=
  fun x y inc more => (p x y more).2 inc

/-- Under D3 the descent bridge is a restatement of this reading
    of I.10 via contraposition for actual attribute dependencies. -/
theorem i10ImpliesAttributeDescent (M : EthicaPartI) (p : M.I10Statement) :
    ∀ x a b, M.Substance x → M.AttributeOf a x → b ≠ a →
      M.attributeNeeds a b → ∃ y, y ≠ x ∧ M.through x y := by
  intro x a b hx ha ne hb
  exact False.elim (p x a hx ha ⟨b,ne,hb⟩)

end EthicaPartI.Audit
