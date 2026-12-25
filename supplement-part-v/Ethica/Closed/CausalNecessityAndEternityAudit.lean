import Ethica.Closed.EternalLoveTransferAudit

namespace EthicaPartI.Core
variable (S : CoreModel)

/-- A3 works within causal cases. Universal occurrence asks for
some operative cause in each such case, not an eternal mark. -/
theorem A3AllAdmissibleCasesIffOperativeCauseCoverage
    (t : EthicaTarget S.val.Thing S.val.Operation) :
    (∀ w, S.val.isCase w → S.val.obtains w t) ↔
    (∀ w, S.val.isCase w → ∃ c, S.val.Given w c t) := by
  classical
  exact ⟨fun obtained w hw => Classical.byContradiction
    (fun no => (A3 S).2 w t no (obtained w hw)),
    fun causes w hw => by
      obtain ⟨c,provided⟩ := causes w hw
      exact (A3 S).1 w c t provided⟩

/-- A sufficient connection to D8 aligns each independently
admissible definition-reading with a causal case and transports
existence back across that alignment. A3 does not itself give it. -/
theorem D8FromUniformCausalCoverageWithDefinitionAlignment
    (x : S.val.Thing)
    (coverage : ∀ w, S.val.isCase w → ∃ c, S.val.Given w c (.existence x))
    (align : ∀ k, S.val.admissibleDefinitionReading k → S.val.ownDefinitionHolds k x →
      ∃ w, S.val.isCase w ∧ (S.val.obtains w (.existence x) → S.val.existsInDefinitionReading k x)) :
    S.val.Eternal x := by
  intro k allowed own
  obtain ⟨w,inCase,reflect⟩ := align k allowed own
  exact reflect ((A3AllAdmissibleCasesIffOperativeCauseCoverage S (.existence x)).mpr coverage w inCase)
end EthicaPartI.Core

namespace EthicaPartI
/-- Change D8's interpretation of definitional existence without
changing any basic causal or ordinary existence data. -/
def excludeFromDefinitionReading (S : CoreModel) (x : S.val.Thing) : CoreModel :=
  ⟨{ S.val with existsInDefinitionReading := fun k y => S.val.existsInDefinitionReading k y ∧ y ≠ x },
    ⟨S.property.d1,S.property.d2Cross,S.property.d3,S.property.d5,
      S.property.a1,S.property.a2,S.property.a3,S.property.a4,S.property.a5,S.property.a6,S.property.a7⟩⟩
end EthicaPartI

#print axioms EthicaPartI.Core.D8FromUniformCausalCoverageWithDefinitionAlignment
#print axioms EthicaPartI.excludeFromDefinitionReading
