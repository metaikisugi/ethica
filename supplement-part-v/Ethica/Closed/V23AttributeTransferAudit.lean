import Ethica.Closed.V23II45TwoIdeas
import Ethica.Closed.V31OccurrenceControl
namespace EthicaPartII.EssenceInvolvementBridges

variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}

/-- Retain the bridge's existing behavior on existence-tagged
ideas and make no involvement registrations on other tags.
The three II.45 bridge laws still hold. -/
def existenceIndexed (Q : EssenceInvolvementBridges N) : EssenceInvolvementBridges N where
  representsActualEssence := Q.representsActualEssence
  involvesAttributeConcept i a := Q.involvesAttributeConcept i a ∧ ∃ x, M.ideatum i = .existence x
  involvesEternalInfiniteDivineEssence i g :=
    Q.involvesEternalInfiniteDivineEssence i g ∧ ∃ x, M.ideatum i = .existence x
  b45ActualModeHasAttributedEssenceIdea := Q.b45ActualModeHasAttributedEssenceIdea
  b45KnowledgeOfEffectUnderAttributeInvolvesAttribute g x a i tag essence cause depends :=
    ⟨Q.b45KnowledgeOfEffectUnderAttributeInvolvesAttribute g x a i tag essence cause depends, x, tag⟩
  b45AttributeConveysDivineEssence g a i hg ag eternal involved :=
    ⟨Q.b45AttributeConveysDivineEssence g a i hg ag eternal involved.1,involved.2⟩

theorem existenceIndexedSameOnExistence (Q : EssenceInvolvementBridges N)
    (i : M.Idea) (g x : M.Thing) (tag : M.ideatum i = .existence x) :
    Q.existenceIndexed.involvesEternalInfiniteDivineEssence i g ↔
      Q.involvesEternalInfiniteDivineEssence i g :=
  ⟨And.left,fun h => ⟨h,x,tag⟩⟩

theorem existenceIndexedNoEssenceInvolvement (Q : EssenceInvolvementBridges N)
    (i : M.Idea) (b g : M.Thing) (tag : M.ideatum i = .essence b) :
    ¬ Q.existenceIndexed.involvesEternalInfiniteDivineEssence i g := by
  rintro ⟨_,x,ex⟩
  exact EthicaTarget.noConfusion (tag.symm.trans ex)

end EthicaPartII.EssenceInvolvementBridges
#print axioms EthicaPartII.EssenceInvolvementBridges.existenceIndexedSameOnExistence
#print axioms EthicaPartII.EssenceInvolvementBridges.existenceIndexedNoEssenceInvolvement
namespace EthicaClosed.ThroughVEternal
open EthicaPartII
variable (F : ThroughVEternal)

/-- An admissible II.45 interpretation certifies the existence-token
and refuses the same divine-involvement predicate for the eternal
essence token of that very body. This is a model of the displayed
bridge family, not a claim about every use of the predicate in Ethics. -/
theorem V23II45SameBodyButInvolvementCanDiffer
    (Q : EssenceInvolvementBridges F.N)
    (h b g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (direct : F.N.directMindObject h b) (hg : F.M.God g) :
    ∃ i j, F.M.ideatum i = .essence b ∧ F.eternal.eternallyConceived i ∧
       F.eternal.contributesToMindEssence i h ∧ F.M.ideatum j = .existence b ∧
       Q.existenceIndexed.involvesEternalInfiniteDivineEssence j g ∧
       ¬ Q.existenceIndexed.involvesEternalInfiniteDivineEssence i g := by
  obtain ⟨i,j,_,ei,et,part,_,ej,_,_,involves⟩ :=
    F.V23II45SameBodyThroughTwoIdeas Q.existenceIndexed h b g human actual direct hg
  exact ⟨i,j,ei,et,part,ej,involves,Q.existenceIndexedNoEssenceInvolvement i b g ei⟩

end EthicaClosed.ThroughVEternal
#print axioms EthicaClosed.ThroughVEternal.V23II45SameBodyButInvolvementCanDiffer

namespace EthicaClosed.ThroughVEternal
open EthicaPartII
variable (F : ThroughVEternal)

/-- The same-attribute transfer, rather than merely its divine-involvement
consequence, can fail in a reading preserving every II.45 field. -/
theorem V23SameBodyAttributeTransferCanFail
    (Q : EssenceInvolvementBridges F.N)
    (h b g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (direct : F.N.directMindObject h b) (hg : F.M.God g) :
    ∃ i j a, F.M.ideatum i = .essence b ∧ F.eternal.eternallyConceived i ∧
       F.eternal.contributesToMindEssence i h ∧ F.N.primaryIdeaFor j h ∧
       F.M.ideatum j = .existence b ∧ F.M.ofAttribute b a ∧ F.M.AttributeOf a g ∧
       Q.existenceIndexed.involvesAttributeConcept j a ∧
       ¬ Q.existenceIndexed.involvesAttributeConcept i a := by
  obtain ⟨u,i,isOwn,et,_,eternal,part,_⟩ := F.V23 h g human actual hg
  obtain ⟨c,j,_,finite,primary,ex,_,unique,_⟩ :=
    F.constitutionLayer.II13 h g human actual hg
  have eq₁ : b = c := unique b direct
  have eq₂ : u = c := unique u isOwn
  subst b; subst u
  obtain ⟨a,ag,atBody,_,inJ,_⟩ :=
    F.constitutionLayer.II45 Q.existenceIndexed g c j hg finite ex
  refine ⟨i,j,a,et,eternal,part,primary,ex,atBody,ag,inJ,?_⟩
  rintro ⟨_,x,equal⟩
  exact EthicaTarget.noConfusion (et.symm.trans equal)
end EthicaClosed.ThroughVEternal

#print axioms EthicaClosed.ThroughVEternal.V23SameBodyAttributeTransferCanFail
