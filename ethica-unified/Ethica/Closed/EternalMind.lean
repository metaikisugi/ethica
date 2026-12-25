import Ethica.Closed.PracticalVirtue
import Ethica.Closed.ConstitutivePerception
import Ethica.PartV.GodAndDuration

namespace EthicaClosed
open EthicaPartII

/-- Common II–V carriers and already-registered supplement families
for the selected persistence, virtue, and bodily-essence chains.
Not a claim that every theorem in those parts is included yet. -/
structure ThroughVEternal extends ThroughIVVirtue where
  eternal : EthicaPartV.EternalAspect toThroughIVVirtue.toThroughIIIPersistence.toThroughII.II.val.val
  /-- Projected *eternal essence* concepts are included in the
  divine power of thought. Unlike just a label of eternity, this
  allows the already-proved I.35 to conclude their existence. -/
  eternalEssenceInPower :
    ∀ g b i, toThroughIVVirtue.toThroughIIIPersistence.toThroughII.I.val.val.God g →
      toThroughIVVirtue.toThroughIIIPersistence.toThroughII.I.val.val.ideatum i = .essence b →
      toThroughIVVirtue.toThroughIIIPersistence.toThroughII.I.val.val.InGod g
        (toThroughIVVirtue.toThroughIIIPersistence.toThroughII.II.val.val.ideaMode i) →
      eternal.necessityAspectOf i b → eternal.eternallyConceived i →
      toThroughIVVirtue.toThroughIIIPersistence.toThroughII.I.val.val.conceivedInPowerOf
        (toThroughIVVirtue.toThroughIIIPersistence.toThroughII.II.val.val.ideaMode i) g
  humanOrigin : HumanEssenceBridges toThroughIVVirtue.toThroughIIIPersistence.toThroughII.II.val.val
  mindOrigin : MindConstitutionBridges toThroughIVVirtue.toThroughIIIPersistence.toThroughII.II.val.val
  mindPart : MindPartBridges toThroughIVVirtue.toThroughIIIPersistence.toThroughII.II.val.val
  finiteIdeas : FiniteIdeaBridges toThroughIVVirtue.toThroughIIIPersistence.toThroughII.II.val.val
  occurrence : ObjectOccurrenceBridges toThroughIVVirtue.toThroughIIIPersistence.toThroughII.II.val.val
  mindBody : MindBodyBridges toThroughIVVirtue.toThroughIIIPersistence.toThroughII.II.val.val

namespace ThroughVEternal
variable (F : ThroughVEternal)

abbrev rootII := F.toThroughIVVirtue.toThroughIIIPersistence.toThroughII

def constitutionLayer : ThroughIIConstitution :=
  ⟨F.rootII,F.humanOrigin,F.mindOrigin,F.mindPart,F.finiteIdeas,F.occurrence,F.mindBody⟩

/-- The projection from divine thought gives the body's essence
    idea before the power premise and I.35 give necessary existence. -/
theorem V22ProjectedEssenceIdea (b : F.rootII.I.val.val.Thing) (finite : F.rootII.I.val.val.FiniteDeterminate b) :
    ∃ g i, F.rootII.I.val.val.God g ∧ F.rootII.I.val.val.ideatum i = .essence b ∧
      F.rootII.I.val.val.InGod g (F.rootII.II.val.val.ideaMode i) ∧
      F.eternal.necessityAspectOf i b ∧ F.eternal.eternallyConceived i := by
  obtain ⟨g,hg,productive⟩ := EthicaPartI.Extended.I25 F.rootII.I
  have different := F.toThroughIVVirtue.toThroughIIIPersistence.finiteIndividualIsNotGod b finite g hg
  have cause := (productive b finite.1 different).2
  have depends := (EthicaPartI.Core.A4 F.rootII.I.val g (.essence b) cause).1
  obtain ⟨whole,full,necessity,only⟩ := F.rootII.II03 g hg
  have locus := (only g).mpr rfl
  obtain ⟨i,target,inGod,aspect,eternal⟩ :=
    F.eternal.b22ProjectBodilyEssenceFromWhole g b whole hg full necessity locus cause depends
  exact ⟨g,i,hg,target,inGod,aspect,eternal⟩

theorem V22 (b : F.rootII.I.val.val.Thing) (finite : F.rootII.I.val.val.FiniteDeterminate b) :
    ∃ g i, F.rootII.I.val.val.God g ∧ F.rootII.I.val.val.ideatum i = .essence b ∧
      F.rootII.I.val.val.InGod g (F.rootII.II.val.val.ideaMode i) ∧
      F.eternal.necessityAspectOf i b ∧ F.eternal.eternallyConceived i ∧
      F.rootII.I.val.val.ExistsNecessarily (F.rootII.II.val.val.ideaMode i) := by
  obtain ⟨g,i,hg,target,inGod,aspect,eternal⟩ := F.V22ProjectedEssenceIdea b finite
  have power := F.eternalEssenceInPower g b i hg target inGod aspect eternal
  have actual := EthicaPartI.Extended.I35 F.rootII.I g (F.rootII.II.val.val.ideaMode i) hg power
  exact ⟨g,i,hg,target,inGod,aspect,eternal,actual⟩

/-- II.13 fixes the same body whose essence idea is obtained from V.22.
    This does not yet identify a constituent of the mind's essence. -/
theorem V23NecessaryIdeaOfDirectBody (h g : F.rootII.I.val.val.Thing)
    (human : F.rootII.II.val.val.human h) (actual : F.rootII.I.val.val.Exists h)
    (hg : F.rootII.I.val.val.God g) :
    ∃ b i, F.rootII.II.val.val.directMindObject h b ∧ F.rootII.I.val.val.ideatum i = .essence b ∧
      F.eternal.necessityAspectOf i b ∧ F.eternal.eternallyConceived i ∧
      F.rootII.I.val.val.ExistsNecessarily (F.rootII.II.val.val.ideaMode i) := by
  obtain ⟨b,_,_,finite,_,_,direct,_,_⟩ := F.constitutionLayer.II13 h g human actual hg
  obtain ⟨_,i,_,tag,_,aspect,eternal,necessary⟩ := F.V22 b finite
  exact ⟨b,i,direct,tag,aspect,eternal,necessary⟩

/-- The actual finite body identified by II.13 cannot be God by I.8.
This removes the old theorem-local `proper` assumption. The
mind-contribution law remains a disclosed bridge. -/
theorem V23 (h g : F.rootII.I.val.val.Thing)
    (human : F.rootII.II.val.val.human h) (actual : F.rootII.I.val.val.Exists h)
    (hg : F.rootII.I.val.val.God g) :
    ∃ b i, F.rootII.II.val.val.directMindObject h b ∧ F.rootII.I.val.val.ideatum i = .essence b ∧
      F.eternal.necessityAspectOf i b ∧ F.eternal.eternallyConceived i ∧
      F.eternal.contributesToMindEssence i h ∧
      F.rootII.I.val.val.ExistsNecessarily (F.rootII.II.val.val.ideaMode i) := by
  obtain ⟨b,i,direct,tag,aspect,eternal,necessary⟩ := F.V23NecessaryIdeaOfDirectBody h g human actual hg
  exact ⟨b,i,direct,tag,aspect,eternal,
    F.eternal.b23SameDirectBodySuppliesEssentialAspect h b i direct tag aspect,necessary⟩

end ThroughVEternal
end EthicaClosed
#print axioms EthicaClosed.ThroughVEternal.V22
#print axioms EthicaClosed.ThroughVEternal.V23
