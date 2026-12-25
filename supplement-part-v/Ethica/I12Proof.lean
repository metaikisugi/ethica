import Ethica.I11Aliter

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

private theorem distinctSubstancesAreAttrDisjoint
    (x y : S.val.val.Thing) (sx : S.val.val.Substance x)
    (sy : S.val.val.Substance y) (different : x ≠ y) :
    S.val.val.DisjointAttributes x y := by
  rintro ⟨a,ax,ay⟩
  exact different (I05 S x y a (I08 S x sx).1 (I08 S y sy).1 sx sy ax ay)

/-- I.12, first retained-nature reductio (CNR 443–448).
    I.7 supplies self-cause: I.6 as cited in the source excludes
    production and is used to refute the inferred production. -/
theorem I12RetainedNatureProduction (s p q : S.val.val.Thing)
    (sx : S.val.val.Substance s) (split : S.val.val.TwoPartDivision s p q)
    (hp : S.val.val.sharesWholeNature p s) (hq : S.val.val.sharesWholeNature q s) : False := by
  have sp := S.property.b12RetentionYieldsSubstantialPart s p sx split.2.2.2.1 hp
  have sq := S.property.b12RetentionYieldsSubstantialPart s q sx split.2.2.2.2.1 hq
  have unlike := distinctSubstancesAreAttrDisjoint S p q sp sq split.2.2.1
  have produced := S.property.b12RetainingInfSelfCausedPartsConstituted s p q split hp hq
    (I08 S p sp).2 (I08 S q sq).2 (I07 S p sp) (I07 S q sq) unlike
  exact I06 S p s sp sx split.1.symm produced

/-- I.12's added reductio (CNR 448–451), kept independent of the
    preceding production contradiction. -/
theorem I12RetainedNatureSeparateExistence (s p q : S.val.val.Thing)
    (sx : S.val.val.Substance s) (split : S.val.val.TwoPartDivision s p q)
    (hp : S.val.val.sharesWholeNature p s) : False := by
  have sp := S.property.b12RetentionYieldsSubstantialPart s p sx split.2.2.2.1 hp
  have disjoint := distinctSubstancesAreAttrDisjoint S p s sp sx split.1
  have none := I02 S p s sp sx disjoint
  have independent := S.property.b12IndependentOfPartAllowsSeparation s p sx split.2.2.2.1
    none (fun a ha => I10 S s a sx ha)
  exact S.property.b12DivisionCannotOmitAComponent s p q split independent

/-- I.12, loss branch. The move from an arbitrary proposed division to
    an equal division preserving loss is an explicit extra premise. -/
theorem I12NonretainingBranch (s p q : S.val.val.Thing)
    (sx : S.val.val.Substance s) (split : S.val.val.TwoPartDivision s p q)
    (hp : ¬ S.val.val.sharesWholeNature p s) (hq : ¬ S.val.val.sharesWholeNature q s) : False := by
  obtain ⟨r,t,eqsplit,equal,hr,ht⟩ :=
    S.property.b12NonretainingSplitHasEqualRefinement s p q split hp hq
  exact (S.property.b12EqualSplitThatLosesNatureDestroysWhole s r t sx eqsplit equal hr ht)
    (S.property.b08SubstantialEssenceIsActual s sx (I07 S s sx))

theorem I12 : S.val.val.I12Statement := by
  classical
  intro s a sx attr div
  obtain ⟨p,q,split⟩ := S.property.b12ConceivedDivisionYieldsSplit s a sx attr div
  have agree := S.property.b12RetentionUniform s p q split
  by_cases hp : S.val.val.sharesWholeNature p s
  · have first := I12RetainedNatureProduction S s p q sx split hp (agree.mp hp)
    have second := I12RetainedNatureSeparateExistence S s p q sx split hp
    exact (And.intro first second).1
  · exact I12NonretainingBranch S s p q sx split hp (fun hq => hp (agree.mpr hq))

/-- Whole conclusion using the separately printed added reductio.
    Kept as a standalone checked path, not a computationally dead term. -/
theorem I12ViaAddedReductio : S.val.val.I12Statement := by
  classical
  intro s a sx attr div
  obtain ⟨p,q,split⟩ := S.property.b12ConceivedDivisionYieldsSplit s a sx attr div
  have agree := S.property.b12RetentionUniform s p q split
  by_cases hp : S.val.val.sharesWholeNature p s
  · exact I12RetainedNatureSeparateExistence S s p q sx split hp
  · exact I12NonretainingBranch S s p q sx split hp (fun hq => hp (agree.mpr hq))

end EthicaPartI.Extended
