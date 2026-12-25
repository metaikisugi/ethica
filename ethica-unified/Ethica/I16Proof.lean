import Ethica.I14c2I15

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- Cardinal witnesses are transported from D6 attributes, not silently
    identified with effects. The coverage and cardinal premises are
    tested as different bridges. -/
theorem I16 : S.val.val.I16Statement := by
  intro g hg
  constructor
  · intro x member
    exact S.property.b16DefinitionsHaveNaturalConsequences g x
      (S.property.b16EachIntelligibleThingFollowsDefinition g x hg member)
  · obtain ⟨a,ainj,aattr⟩ := hg.2.1
    obtain ⟨out,oinj,props⟩ := S.property.b16AttributesHaveDistinctIntelligibleConsequences g hg
    refine ⟨fun n => out ⟨a n,aattr n⟩,?_,?_⟩
    · intro m n h
      exact ainj m n (congrArg Subtype.val (oinj _ _ h))
    · intro n
      have prop := props ⟨a n,aattr n⟩
      exact ⟨prop.1,S.property.b16DefinitionsHaveNaturalConsequences g _ prop.2⟩

theorem I16c1 : S.val.val.I16c1Statement := by
  intro g hg x hx
  exact S.property.b16c1NecessityIsEfficientProduction g x hg hx ((I16 S g hg).1 x hx)

theorem I16c2 : S.val.val.I16c2Statement := by
  intro g hg x hx
  have follows := (I16 S g hg).1 x hx
  exact ⟨I16c1 S g hg x hx,follows,fun accidental => accidental.2 follows⟩

theorem I16c3 : S.val.val.I16c3Statement := by
  intro g hg
  refine ⟨I16c1 S g hg,?_⟩
  intro c ne causes
  exact I06cMainRepaired S g c hg.1 ne
    (S.property.b07ForeignExistenceCauseIsProduction c g hg.1 ne causes)

end EthicaPartI.Extended
