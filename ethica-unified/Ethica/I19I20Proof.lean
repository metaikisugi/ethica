import Ethica.I17I18Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- The proof term uses D8's definitional-reading coordinate, not the
    quantification over possible cases or the endlessly-durable predicate. -/
theorem I19 : S.val.val.I19Statement := by
  intro g hg
  have essence := I07 S g hg.1
  have eternal : S.val.val.Eternal g := fun k hd hdg =>
    S.property.b19SubstantialEssenceEntailsExistenceInDefinition g k hg.1 essence hd hdg
  exact ⟨eternal,fun a ha => S.property.b19ConstitutiveAttributeInheritsDefinitionalEternity g a hg ha eternal⟩

/-- The earlier existence proof directly recurs in this scholium,
    before the subsequent identity of essence and existence. -/
theorem I19ScholNecessityAndEternity (g : S.val.val.Thing) (hg : S.val.val.God g) :
    S.val.val.ExistsNecessarily g ∧ S.val.val.Eternal g :=
  ⟨I11GivenCandidate S g hg,(I19 S g hg).1⟩

/-- Constitutive identity, not coextensive truth. Both identifications
    are made through exactly the same attribute ground. -/
theorem I20 : S.val.val.I20Statement := by
  intro g hg
  obtain ⟨f,_,attributes⟩ := hg.2.1
  have ha := attributes 0
  have eternity := I19 S g hg
  have constitution := S.property.b20AttributeGroundConstitutesEssence g (f 0) hg ha
  have existence := S.property.b20DefinitionalEternityMakesGroundConstitutiveOfExistence
    g (f 0) hg ha eternity.1 (eternity.2 (f 0) ha)
  exact constitution.symm.trans existence

theorem I20c1 : S.val.val.I20c1Statement := by
  intro g hg
  have t := S.property.b20c1EternalExistenceMakesItsAspectEternallyTrue g hg (I19 S g hg).1
  exact ⟨t,(I20 S g hg).symm ▸ t⟩

theorem I20c2 : S.val.val.I20c2Statement := by
  intro g hg w v hw hv
  have necessary := I11GivenCandidate S g hg
  refine ⟨⟨fun _ => necessary v hv,fun _ => necessary w hw⟩,?_⟩
  intro a ha
  have truth : S.val.val.AspectEternallyTrue g (S.val.val.constitutiveGround a g) :=
    (S.property.b20AttributeGroundConstitutesEssence g a hg ha).symm ▸ (I20c1 S g hg).2
  have all := S.property.b20c2EternalTruthHoldsInAdmissibleCases g _ hg truth
  have ew := (S.property.b20c2GroundTruthCoordinatesAttributeExpression g a w hg ha hw).mp (all w hw)
  have ev := (S.property.b20c2GroundTruthCoordinatesAttributeExpression g a v hg ha hv).mp (all v hv)
  exact ⟨fun _ => ev,fun _ => ew⟩

end EthicaPartI.Extended
