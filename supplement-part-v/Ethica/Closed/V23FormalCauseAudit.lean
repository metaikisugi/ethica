import Ethica.Closed.V23AttributeTransferAudit

namespace EthicaClosed.ThroughVEternal
open EthicaPartII
variable (F : ThroughVEternal)

/-- II.5 applies to the actual formal mode of the exact V.23 idea.
Its result explains that idea-mode under Thought, not the existence
or essence of its bodily target, and leaves II.45 involvement open. -/
theorem V23FormalModeHasThoughtCauseWithoutDivineInvolvement
    (Q : EssenceInvolvementBridges F.N)
    (h b g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (direct : F.N.directMindObject h b) (hg : F.M.God g) :
    ∃ i a, F.M.ideatum i = .essence b ∧ F.eternal.eternallyConceived i ∧
      F.eternal.contributesToMindEssence i h ∧ F.M.thoughtAttribute a ∧
      F.N.formalCauseAsAttribute g a (.existence (F.N.ideaMode i)) ∧
      ¬ Q.existenceIndexed.involvesEternalInfiniteDivineEssence i g := by
  obtain ⟨u,i,own,tag,_,eternal,part,necessary⟩ := F.V23 h g human actual hg
  obtain ⟨c,_,_,_,_,_,_,unique,_⟩ := F.constitutionLayer.II13 h g human actual hg
  have eq : u = b := (unique u own).trans (unique b direct).symm
  subst u
  have real := necessary F.M.actualCase F.rootII.I.property.b13ActualCaseAdmissible
  obtain ⟨a,thought,cause,_⟩ := EthicaPartII.Extended.II05 F.rootII.I F.rootII.II g i hg real
  exact ⟨i,a,tag,eternal,part,thought,cause,Q.existenceIndexedNoEssenceInvolvement i b g tag⟩
end EthicaClosed.ThroughVEternal

#print axioms EthicaClosed.ThroughVEternal.V23FormalModeHasThoughtCauseWithoutDivineInvolvement
