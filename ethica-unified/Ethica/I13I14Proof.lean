import Ethica.I12Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- I.13 does not shorten its retained branch to I.12: the source
    uses I.5, and the loss branch invokes the necessary-existence proof. -/
theorem I13 : S.val.val.I13Statement := by
  classical
  rintro g hg ⟨p,q,split⟩
  have hgActual : S.val.val.Exists g :=
    I11GivenCandidate S g hg S.val.val.actualCase S.property.b13ActualCaseAdmissible
  have uniform := S.property.b12RetentionUniform g p q split
  by_cases hp : S.val.val.sharesWholeNature p g
  · have sp := S.property.b12RetentionYieldsSubstantialPart g p hg.1 split.2.2.2.1 hp
    have ap := S.property.b08SubstantialEssenceIsActual p sp (I07 S p sp)
    obtain ⟨a,pa,ga⟩ := S.property.b13RetainedAbsoluteNatureSharesAnAttribute g p hg split.2.2.2.1 hp
    exact split.1 (I05 S p g a ap hgActual sp hg.1 pa ga)
  · have hq : ¬ S.val.val.sharesWholeNature q g := fun h => hp (uniform.mpr h)
    obtain ⟨r,t,split',mag,hr,ht⟩ :=
      S.property.b12NonretainingSplitHasEqualRefinement g p q split hp hq
    exact (S.property.b12EqualSplitThatLosesNatureDestroysWhole g r t hg.1 split' mag hr ht) hgActual

/-- The source’s 'from these' is checked using the parent proposition
    on D6 bearers and I.12 on any other proposed substantial split. -/
theorem I13c : S.val.val.I13cStatement := by
  classical
  intro s sx
  by_cases god : S.val.val.God s
  · exact I13 S s god
  · rintro ⟨p,q,split⟩
    obtain ⟨a,attr,division⟩ :=
      S.property.b13EachDivisibleSubstanceHasTrueDivisionAttribute s p q sx split
    exact I12 S s a sx attr division

theorem I13cCorporeal (s : S.val.val.Thing)
    (sx : S.val.val.Substance s) (_corporeal : S.val.val.physicalBody s) :
    S.val.val.Indivisible s := I13c S s sx

/-- Scholium's shorter retained-part argument. The missing scope
    consists of establishing that the proper part is considered here
    as substantial; this branch is kept separate from the corollary. -/
theorem I13ScholRetainedPart (s p q : S.val.val.Thing)
    (sx : S.val.val.Substance s) (split : S.val.val.TwoPartDivision s p q)
    (sp : S.val.val.Substance p) : False := by
  obtain ⟨k,f⟩ := S.property.b13ScholSubstantialProperPartFinite s p q sx split sp
  exact (I08 S p sp).2 k f

/-- The two parts of I.14 are separate calls. Existence passes through
    I.11 and D6 coverage; the conceptual branch then uses that first
    result, rather than treating non-existence and inconceivability alike. -/
theorem I14 : S.val.val.I14Statement := by
  obtain ⟨g,hg,necessary⟩ := I11 S
  have actual : S.val.val.Exists g := necessary S.val.val.actualCase S.property.b13ActualCaseAdmissible
  have unique : ∀ s, S.val.val.Exists s → S.val.val.Substance s → s = g := by
    intro s hs sx
    obtain ⟨a,sa,positive⟩ := S.property.b14AnyActualSubstanceHasAffirmativeAttribute s hs sx
    exact I05 S s g a hs actual sx hg.1 sa (hg.2.2.1 a positive)
  refine ⟨g,hg,actual,unique,?_⟩
  intro s conceptual
  have sx := S.property.b14SubstanceConceptionHasSubstantialBearer s conceptual
  exact unique s (S.property.b08SubstantialEssenceIsActual s sx (I07 S s sx)) sx

theorem I14c1 : S.val.val.I14c1Statement := by
  obtain ⟨g,hg,actual,unique,_⟩ := I14 S
  exact ⟨g,actual,hg,unique⟩

end EthicaPartI.Extended
