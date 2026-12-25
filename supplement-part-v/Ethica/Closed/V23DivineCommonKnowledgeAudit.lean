import Ethica.Closed.V23AttributeTransferAudit
import Ethica.Closed.DivineKnowledgeAndVolition

namespace EthicaPartII.DivineKnowledgeBridges
variable {M : EthicaPartI} {N : Vocabulary M} {W : BodyMotion N}
  {Q : EssenceInvolvementBridges N} {S : CommonalityVocabulary N}
  {C : AffectionContent W} {K : CommonNotionBridges N S C}

/-- Weakening the involvement predicate retains all three fields of
the existing II.46–47 common-knowledge bridge. -/
def restrictToExistence (D : DivineKnowledgeBridges N Q S C K) :
    DivineKnowledgeBridges N Q.existenceIndexed S C K where
  divineEssenceFeature := D.divineEssenceFeature
  b46EssenceIsCommonAtBothScales g i involves :=
    D.b46EssenceIsCommonAtBothScales g i involves.1
  b47AccessibleConcreteAffection := D.b47AccessibleConcreteAffection
  b46AffectionPreservesDivineAspect := D.b46AffectionPreservesDivineAspect
end EthicaPartII.DivineKnowledgeBridges

namespace EthicaClosed.ThroughVEternal
open EthicaPartII
variable (F : ThroughVEternal)

/-- II.47 can give the very same mind adequate divine common
knowledge even though its own V.23 essence idea is not the
idea that supplies involvement for that route. -/
theorem V23EssenceIdeaMayLackInvolvementDespiteII47
    (W : BodyMotion F.N) (L : InteractionLaws W) (C : AffectionContent W)
    (Q : EssenceInvolvementBridges F.N) (S : CommonalityVocabulary F.N)
    (K : CommonNotionBridges F.N S C) (D : DivineKnowledgeBridges F.N Q S C K)
    (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b i j k, F.N.directMindObject h b ∧ F.M.ideatum i = .essence b ∧
      F.eternal.contributesToMindEssence i h ∧ F.N.primaryIdeaFor j h ∧
      Q.existenceIndexed.involvesEternalInfiniteDivineEssence j g ∧
      ¬ Q.existenceIndexed.involvesEternalInfiniteDivineEssence i g ∧
      K.isIdeaOfFeature k (D.divineEssenceFeature g) ∧
      F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k := by
  obtain ⟨b,j,_,_,_,k,own,primary,_,_,_,divine,feature,seen,adequate⟩ :=
    F.constitutionLayer.II47 W L C Q.existenceIndexed S K D.restrictToExistence h g human actual hg
  obtain ⟨u,i,direct,tag,_,_,part,_⟩ := F.V23 h g human actual hg
  obtain ⟨c,_,_,_,_,_,_,unique,_⟩ := F.constitutionLayer.II13 h g human actual hg
  have eq : u = b := (unique u direct).trans (unique b own).symm
  subst u
  exact ⟨b,i,j,k,own,tag,part,primary,divine,
    Q.existenceIndexedNoEssenceInvolvement i b g tag,feature,seen,adequate⟩
end EthicaClosed.ThroughVEternal

#print axioms EthicaClosed.ThroughVEternal.V23EssenceIdeaMayLackInvolvementDespiteII47
