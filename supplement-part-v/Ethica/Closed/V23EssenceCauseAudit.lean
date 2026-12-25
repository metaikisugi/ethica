import Ethica.Closed.V23AttributeTransferAudit

namespace EthicaClosed.ThroughVEternal
open EthicaPartII
variable (F : ThroughVEternal)

/-- I.25 and I.A4 already supply an essence-specific cause and
knowledge dependence on God. Neither forces the attribute concept
on the idea picked by V.23 under the registered II.45 laws. -/
theorem V23EssenceCauseAndKnowledgeDependencyDoNotGiveAttributeConcept
    (Q : EssenceInvolvementBridges F.N)
    (h b g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (direct : F.N.directMindObject h b) (hg : F.M.God g) :
    ∃ i j a, F.M.ideatum i = .essence b ∧ F.eternal.eternallyConceived i ∧
      F.eternal.contributesToMindEssence i h ∧ F.M.ideatum j = .existence b ∧
      F.M.ofAttribute b a ∧ F.M.AttributeOf a g ∧ F.M.causes g (.essence b) ∧
      F.M.dependsForKnowledge (.essence b) g ∧
      Q.existenceIndexed.involvesAttributeConcept j a ∧
      ¬ Q.existenceIndexed.involvesAttributeConcept i a := by
  obtain ⟨i,j,a,et,eternal,part,_,ex,atB,atG,yes,no⟩ :=
    F.V23SameBodyAttributeTransferCanFail Q h b g human actual direct hg
  obtain ⟨c,_,_,finite,_,_,_,unique,_⟩ :=
    F.constitutionLayer.II13 h g human actual hg
  have eq : b = c := unique b direct
  subst b
  obtain ⟨g',hg',productive⟩ := EthicaPartI.Extended.I25 F.rootII.I
  let S := F.rootII.I
  obtain ⟨_,_,_,uniqueGod⟩ := EthicaPartI.Extended.I14c1 S
  have real₁ := EthicaPartI.Extended.I11GivenCandidate S g' hg' S.val.val.actualCase S.property.b13ActualCaseAdmissible
  have real₂ := EthicaPartI.Extended.I11GivenCandidate S g hg S.val.val.actualCase S.property.b13ActualCaseAdmissible
  have same : g' = g := (uniqueGod g' real₁ hg'.1).trans (uniqueGod g real₂ hg.1).symm
  subst g'
  have diff := F.toThroughIVVirtue.toThroughIIIPersistence.finiteIndividualIsNotGod c finite g hg
  have cause := (productive c finite.1 diff).2
  exact ⟨i,j,a,et,eternal,part,ex,atB,atG,cause,(EthicaPartI.Core.A4 F.rootII.I.val g (.essence c) cause).1,yes,no⟩

end EthicaClosed.ThroughVEternal

#print axioms EthicaClosed.ThroughVEternal.V23EssenceCauseAndKnowledgeDependencyDoNotGiveAttributeConcept
