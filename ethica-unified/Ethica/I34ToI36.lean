import Ethica.I32I33Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- Equal causal extension is not itself equality of aspects. The
    extensionality postulate and both interpretation profiles are
    explicitly recorded. -/
theorem I34 : S.val.val.I34Statement := by
  intro g hg
  have self := I07 S g hg.1
  apply S.property.b34AspectProfilesSeparate g _ _ hg
  intro x
  rw [S.property.b34PowerProfile g hg self x, S.property.b34EssenceProfile g hg self x]
  constructor
  · rintro (equal | ⟨scope,_⟩)
    · exact .inl equal
    · exact .inr ⟨scope,(I16 S g hg).1 x scope⟩
  · rintro (equal | ⟨scope,_⟩)
    · exact .inl equal
    · exact .inr ⟨scope,I16c1 S g hg x scope⟩

theorem I35 : S.val.val.I35Statement := by
  intro g x hg conception
  have inside := S.property.b35PowerConceptionHasObjectInProfile g x hg conception
  have identity := I34 S g hg
  have inEssence : S.val.val.aspectIncludesThing g (S.val.val.essenceAspect g) x := identity ▸ inside
  rcases (S.property.b34EssenceProfile g hg (I07 S g hg.1) x).mp inEssence with same | ⟨scope,follow⟩
  · exact same.symm ▸ I11GivenCandidate S g hg
  · exact S.property.b35EssentialConsequenceNecessarilyExists g x hg scope follow

theorem I36 : S.val.val.I36Statement := by
  classical
  obtain ⟨g,hg,classification⟩ := I25c S
  obtain ⟨f,_,follows⟩ := (I16 S g hg).2
  intro x actual
  by_cases same : x = g
  · exact ⟨f 0,.inl (same.symm ▸ (follows 0).2)⟩
  · obtain ⟨aff,a,attr,_,constitutive⟩ := classification x actual same
    have expressEssence :=
      S.property.b36ModalExpressionExpressesEssence g x a hg aff attr constitutive
    have expressPower : S.val.val.expressesAspectDeterminately x g (S.val.val.powerAspect g) :=
      (I34 S g hg).symm ▸ expressEssence
    obtain ⟨y,localEffect⟩ := S.property.b36ExpressedPowerGivesLocalEffect g x hg expressPower ⟨f 0,follows 0⟩
    exact ⟨y,.inr localEffect⟩

end EthicaPartI.Extended
