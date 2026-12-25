import Ethica.Closed.EternalMind
import Ethica.Closed.RationalCertainty

namespace EthicaClosed.ThroughVEternal
open EthicaPartII
variable (F : ThroughVEternal)
abbrev M := F.rootII.I.val.val
abbrev N := F.rootII.II.val.val

/-- The established route to II.45 is available for the same direct
body when one supplies its primary existence-idea by II.13. The
essential idea of V.23 remains distinct. This theorem does not move
II.45's involvement conclusion across that distinction. -/
theorem V23II45SameBodyThroughTwoIdeas
    (Q : EssenceInvolvementBridges F.N)
    (h b g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (direct : F.N.directMindObject h b) (hg : F.M.God g) :
    ∃ i j a, F.M.ideatum i = .essence b ∧ F.eternal.eternallyConceived i ∧
      F.eternal.contributesToMindEssence i h ∧ F.N.primaryIdeaFor j h ∧
      F.M.ideatum j = .existence b ∧ i ≠ j ∧ F.M.AttributeOf a g ∧
      Q.involvesEternalInfiniteDivineEssence j g := by
  obtain ⟨u,i,isOwn,essence,_,eternal,essential,_⟩ := F.V23 h g human actual hg
  obtain ⟨c,j,_,finite,primary,existsTag,_,unique,_⟩ :=
    F.constitutionLayer.II13 h g human actual hg
  have bEq : b = c := unique b direct
  have uEq : u = c := unique u isOwn
  subst b; subst u
  obtain ⟨a,ag,_,_,_,involves⟩ := F.constitutionLayer.II45 Q g c j hg finite existsTag
  refine ⟨i,j,a,essence,eternal,essential,primary,existsTag,?_,ag,involves⟩
  intro eq
  exact EthicaTarget.noConfusion (essence.symm.trans (eq.symm ▸ existsTag))

end EthicaClosed.ThroughVEternal
