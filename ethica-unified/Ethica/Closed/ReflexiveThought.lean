import Ethica.Closed.AffectionPerception
import Ethica.PartII.II20II21

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : EthicaClosed.ThroughIIConstitution)

structure ReflectionLayer where
  links : ReflectiveBridges F.N

/-- Same actual primary mode, one reflection of it, the same
divine bearer and one common attribute for the formal explanation.
This does not assert numerical equality of either idea or its cause. -/
theorem II20ForChosenBody (R : ReflectionLayer F) (h g b : F.M.Thing) (j : F.M.Idea)
    (human : F.N.human h) (hg : F.M.God g) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence b) (finite : F.M.FiniteDeterminate b) :
    ∃ i a, F.M.ideatum i = .existence (F.N.ideaMode j) ∧
      F.M.Exists (F.N.ideaMode i) ∧ F.M.InGod g (F.N.ideaMode i) ∧
      F.M.thoughtAttribute a ∧
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode j) ∧
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode i) ∧
      ∃ p : F.M.Idea, F.M.causes (F.N.ideaMode p) (.existence (F.N.ideaMode i)) := by
  let I := F.toThroughII.I
  let T := F.toThroughII.II
  obtain ⟨a,ga,thought,all⟩ := Extended.II01 I T g hg
  obtain ⟨root,full,necessary,_⟩ := F.toThroughII.II03 g hg
  have ac := I.property.b13ActualCaseAdmissible
  obtain ⟨i,o,ri,ai,operative⟩ := R.links.b20ComprehensiveThoughtSuppliesReflectiveCandidate
    g a root h j hg ga thought full (necessary _ ac) human primary
  have jFinite := F.finiteIdeas.b09ActualSingularIdeaHasFiniteFormalMode j ⟨b,tag,finite⟩
  let state : OperativeIdeaState F.N F.M.actualCase := ⟨(i,o),⟨F.N.ideaMode j,ri,jFinite⟩,operative⟩
  obtain ⟨p,_,cause,_⟩ := Extended.II09OneStep I T F.finiteIdeas _ ac state
  have explained (k : F.M.Idea) (ak : F.M.Exists (F.N.ideaMode k)) :
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode k) := by
    obtain ⟨mode,particular⟩ := T.property.b05ActualFormalIdeaIsAParticularThought k ak
    have origin := (Extended.II06 I T g (F.N.ideaMode k) a hg ak mode ga (all _ particular)).1
    exact F.toThroughII.explanation.realize g a _ mode origin
  obtain ⟨d,hd,ad,situated,_⟩ := EthicaPartI.Extended.I15 I
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 I
  have ga₀ := EthicaPartI.Extended.I11GivenCandidate I g hg _ ac
  have same : d = g := (unique d (ad _ ac) hd.1).trans (unique g ga₀ hg.1).symm
  exact ⟨i,a,ri,ai,same ▸ (situated _ ai).1,thought,explained j jFinite.1,explained i ai,p.val.1,cause⟩

theorem II20 (R : ReflectionLayer F) (h g : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b j i a, F.N.directMindObject h b ∧ F.N.primaryIdeaFor j h ∧
      F.M.ideatum j = .existence b ∧ F.M.ideatum i = .existence (F.N.ideaMode j) ∧
      F.M.Exists (F.N.ideaMode i) ∧ F.M.InGod g (F.N.ideaMode i) ∧ F.M.thoughtAttribute a ∧
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode j) ∧
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode i) ∧
      ∃ p : F.M.Idea, F.M.causes (F.N.ideaMode p) (.existence (F.N.ideaMode i)) := by
  obtain ⟨b,j,_,finite,primary,tag,own,_,_⟩ := F.II13 h g human actual hg
  obtain ⟨i,a,evidence⟩ := F.II20ForChosenBody R h g b j human hg primary tag finite
  exact ⟨b,j,i,a,own,primary,tag,evidence⟩

theorem II21 (R : ReflectionLayer F) (h g : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b j i, F.N.directMindObject h b ∧ F.N.primaryIdeaFor j h ∧ F.M.ideatum j = .existence b ∧
      R.links.unionOfIdeaAndThing j b ∧ F.M.ideatum i = .existence (F.N.ideaMode j) ∧
      F.M.Exists (F.N.ideaMode i) ∧ F.M.InGod g (F.N.ideaMode i) ∧
      R.links.unionOfIdeaAndThing i (F.N.ideaMode j) := by
  obtain ⟨b,j,_,finite,primary,tag,own,_,perceives⟩ := F.II13 h g human actual hg
  have first := R.links.b21ActualObjectAndPerceptionSupportFirstUnion h b j primary own tag finite (by
    intro o occurs
    obtain ⟨i,rep,_,_,see⟩ := perceives o occurs
    exact ⟨i,rep,see⟩)
  obtain ⟨i,_,ri,ai,inGod,_⟩ := F.II20ForChosenBody R h g b j human hg primary tag finite
  exact ⟨b,j,i,own,primary,tag,first,ri,ai,inGod,
    R.links.b21PreservesSameUnionUnderOneLevelOfReflection b j i first tag ri ai⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.II20ForChosenBody
#print axioms EthicaClosed.ThroughIIConstitution.II20
#print axioms EthicaClosed.ThroughIIConstitution.II21
