import Ethica.Closed.V31OccurrenceControl

namespace EthicaClosed.ThroughVEternal
open EthicaPartII
variable (F : ThroughVEternal)

/-- A possible repair states an attribute-level transfer between
the two tokens of the same body. This is not a reassertion of the
resulting divine-involvement predicate. The latter follows by I.19
and the existing final II.45 bridge if the transfer is supplied. -/
theorem V23DivineInvolvementThroughSameAttribute
    (Q : EssenceInvolvementBridges F.N)
    (h b g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (direct : F.N.directMindObject h b) (hg : F.M.God g)
    (transfer : ∀ i j a, F.M.ideatum i = .essence b →
      F.eternal.contributesToMindEssence i h → F.N.primaryIdeaFor j h →
      F.M.ideatum j = .existence b → F.M.ofAttribute b a →
      Q.involvesAttributeConcept j a → Q.involvesAttributeConcept i a) :
    ∃ i j a, F.M.ideatum i = .essence b ∧ F.eternal.contributesToMindEssence i h ∧
      F.M.ideatum j = .existence b ∧ F.M.AttributeOf a g ∧
      Q.involvesAttributeConcept i a ∧ Q.involvesEternalInfiniteDivineEssence i g := by
  obtain ⟨u,i,isOwn,et,_,_,part,_⟩ := F.V23 h g human actual hg
  obtain ⟨c,j,_,finite,primary,existsTag,_,unique,_⟩ :=
    F.constitutionLayer.II13 h g human actual hg
  have bEq : b = c := unique b direct
  have uEq : u = c := unique u isOwn
  subst b; subst u
  obtain ⟨a,ag,atBody,_,inJ,_⟩ := F.constitutionLayer.II45 Q g c j hg finite existsTag
  have inI := transfer i j a et part primary existsTag atBody inJ
  have timeless := (EthicaPartI.Extended.I19 F.rootII.I g hg).2 a ag
  exact ⟨i,j,a,et,part,existsTag,ag,inI,Q.b45AttributeConveysDivineEssence g a i hg ag timeless inI⟩

end EthicaClosed.ThroughVEternal
#print axioms EthicaClosed.ThroughVEternal.V23DivineInvolvementThroughSameAttribute
