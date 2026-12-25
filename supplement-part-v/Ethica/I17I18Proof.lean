import Ethica.I16Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- I.15 rules out an outside determiner only through a named bridge.
    I.16 supplies the law-of-nature half, not that bridge itself. -/
theorem I17 : S.val.val.I17Statement := by
  intro g hg
  obtain ⟨d,hd,_,being,_⟩ := I15 S
  obtain ⟨h,_,_,unique,_⟩ := I14 S
  have gdeq : g = d :=
    (unique g (I11GivenCandidate S g hg S.val.val.actualCase S.property.b13ActualCaseAdmissible) hg.1).trans
      (unique d (I11GivenCandidate S d hd S.val.val.actualCase S.property.b13ActualCaseAdmissible) hd.1).symm
  have noExternal : ∀ c, c ≠ g → ¬ S.val.val.externallyFixesOperation c g := by
    intro c ne fixes
    have outside := S.property.b17ExternalDeterminerIsOutsideGod g c hg ne fixes
    exact outside.2 (gdeq.symm ▸ (being c outside.1).1)
  exact ⟨S.property.b17NaturalConsequencesAndUnforcedAction g hg (I16 S g hg).1 noExternal,noExternal⟩

theorem I17c1 : S.val.val.I17c1Statement := by
  classical
  intro g hg c hc
  apply Classical.byContradiction
  intro nonperfect
  obtain ⟨separate,fixes⟩ := S.property.b17c1AlienIncitementIsExternalDetermination g c hg hc nonperfect
  exact (I17 S g hg).2 c separate fixes

theorem I17c2 : S.val.val.I17c2Statement := by
  obtain ⟨g,_,hg,unique⟩ := I14c1 S
  have necessary := I11GivenCandidate S g hg
  have hgFree : S.val.val.Free g :=
    ⟨S.property.b17c2SubstantialSelfCauseSuffices g hg.1 necessary (I07 S g hg.1),
      (I17 S g hg).1⟩
  obtain ⟨f,_,hf⟩ := (I16 S g hg).2
  refine ⟨g,hg,⟨hgFree,⟨.existence (f 0),I16c1 S g hg (f 0) (hf 0).1⟩⟩,?_⟩
  intro x free
  have sx := S.property.b17c2IntrinsicSufficiencyIsSubstantial x free.1.1
  exact unique x (S.property.b08SubstantialEssenceIsActual x sx (I07 S x sx)) sx

/-- I.18 keeps immanent existence-causation of distinct effects separate
    from the self-cause of the one substance. -/
theorem I18 : S.val.val.I18Statement := by
  classical
  obtain ⟨g,hg,nec,being,_⟩ := I15 S
  obtain ⟨_,_,_,unique,_⟩ := I14 S
  have ug (x : S.val.val.Thing) (hx : S.val.val.Exists x) (sx : S.val.val.Substance x) :
      x = g := (unique x hx sx).trans
        (unique g (nec S.val.val.actualCase S.property.b13ActualCaseAdmissible) hg.1).symm
  refine ⟨g,hg,?_,fun x hx _ => (being x hx).1,ug⟩
  intro x hx
  by_cases e : x = g
  · exact .inl ⟨e,I07 S x (e.symm ▸ hg.1)⟩
  · exact .inr ⟨I16c1 S g hg x (S.property.b18ActualEffectInIntellectScope g x hg hx e),
      (being x hx).1⟩

end EthicaPartI.Extended
