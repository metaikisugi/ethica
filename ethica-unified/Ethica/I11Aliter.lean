import Ethica.I11Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- First Aliter (CNR 360–390), with explicit obstacles and their
    internal, same-attribute, and disjoint-attribute branches.
    It does not invoke I.11 or the primary conceivability bridge. -/
theorem I11AliterOneGivenCandidate (g : S.val.val.Thing) (hg : S.val.val.God g) :
    S.val.val.ExistsNecessarily g := by
  classical
  intro w hw
  apply Classical.byContradiction
  intro absent
  rcases S.property.b11aNonexistenceHasReason g w hg hw absent with internal | external
  · exact (S.property.b11aInternalObstacleExcludesIntrinsicExistence g internal) (I07 S g hg.1)
  · obtain ⟨x,different,obstacle⟩ := external
    have sx := S.property.b11aExternalBlockerIsSubstantialAndPresent w x g hg hw different obstacle
    by_cases shared : ∃ a, S.val.val.AttributeOf a x ∧ S.val.val.AttributeOf a g
    · obtain ⟨a,ax,ag⟩ := shared
      have xActual := S.property.b08SubstantialEssenceIsActual x sx.1 (I07 S x sx.1)
      have gActual := S.property.b08SubstantialEssenceIsActual g hg.1 (I07 S g hg.1)
      have same := I05 S x g a xActual gActual sx.1 hg.1 ax ag
      exact absent (same ▸ sx.2)
    · exact I02 S x g sx.1 hg.1 shared (S.property.b11aExternalBlockerSharesFeature w x g obstacle)

theorem I11AliterOne : S.val.val.I11Statement := by
  obtain ⟨g,hg⟩ := S.property.b11GodCandidate
  exact ⟨g,hg,I11AliterOneGivenCandidate S g hg⟩

/-- A1's in-self or in-another alternatives, routed through the same
    D3/D5 classification used by I.4. Either yields a substance. -/
theorem I11AliterTwoNecessaryBearer :
    ∃ x, S.val.val.Substance x ∧ S.val.val.ExistsNecessarily x := by
  obtain ⟨w,hw⟩ := S.property.b11bSomethingActuallyExists
  rcases I04Classification S w hw with substance | ⟨s,hs,_⟩
  · exact ⟨w,substance,S.property.b11bSubstantialEssenceAcrossCases w substance (I07 S w substance)⟩
  · exact ⟨s,hs,S.property.b11bSubstantialEssenceAcrossCases s hs (I07 S s hs)⟩

/-- Second Aliter (CNR 391–399), as a reductio on necessary existence
    of an absolutely infinite thing. A member of the D6 class is needed
    as the comparison target, but this alone does not make it necessary. -/
theorem I11AliterTwo : S.val.val.I11Statement := by
  classical
  obtain ⟨x,_,necessary⟩ := I11AliterTwoNecessaryBearer S
  apply Classical.byContradiction
  intro none
  have hx : ¬ S.val.val.God x := fun h => none ⟨x,h,necessary⟩
  obtain ⟨g,hg⟩ := S.property.b11GodCandidate
  have hgNotNec : ¬ S.val.val.ExistsNecessarily g := fun h => none ⟨g,hg,h⟩
  exact (S.property.b11bNonGodCannotOutpowerGod x g hx hg)
    (S.property.b11bLackOfNecessityLowersPower x g necessary hg hgNotNec)

end EthicaPartI.Extended

namespace EthicaPartI.Audit

/-- Once every blocker is ruled out, the sufficient-reason bridge
    is equivalent to necessity for the selected candidate. -/
theorem obstacleCoverageIffNecessityWhenNoObstacles (M : EthicaPartI) (g : M.Thing)
    (nInside : ¬ M.hasInternalObstacle g)
    (nOutside : ∀ w, M.isCase w → ¬ ∃ x, x ≠ g ∧ M.wouldPrevent w x g) :
    (∀ w, M.isCase w → ¬ M.existsIn w g →
      M.hasInternalObstacle g ∨ ∃ x, x ≠ g ∧ M.wouldPrevent w x g) ↔
    M.ExistsNecessarily g := by
  classical
  constructor
  · intro cover w hw
    apply Classical.byContradiction
    intro absent
    exact (cover w hw absent).elim nInside (nOutside w hw)
  · intro necessary w hw absent
    exact False.elim (absent (necessary w hw))

end EthicaPartI.Audit
