import Ethica.Closed.ConstitutivePerception
import Ethica.PartII.ModelScopeAudit

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartI EthicaPartII
variable (F : ThroughIIConstitution)

/-- Global case necessity is compatible with being finite in kind.
    It is the kind component, not global contingency, that blocks
    the stable-infinite branch. -/
theorem II13PrimaryBodyNecessaryYetNotStable (h g : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) (god : F.M.God g) :
    ∃ b j, F.N.Body b ∧ F.M.FiniteDeterminate b ∧ F.N.primaryIdeaFor j h ∧
      F.M.ideatum j = .existence b ∧ F.N.directMindObject h b ∧
      F.M.ExistsNecessarily b ∧ ¬ F.M.StableInfiniteEffect b ∧
      ∃ w, F.N.intrinsicCaseAdmissible w ∧ ¬ F.N.intrinsicExists w h := by
  obtain ⟨b,j,body,finite,primary,tag,direct,_,_⟩ := F.II13 h g human actual god
  obtain ⟨k,kind⟩ := finite.2.2
  obtain ⟨_,w,_,admissible,_,absent⟩ := (F.toThroughII.II.val.property.a1 h human).2
  exact ⟨b,j,body,finite,primary,tag,direct,
    actualExistenceImpliesCompleteOrderNecessity F.toThroughII.I b finite.1,
    fun stable => stable.1 k kind,⟨w,admissible,absent⟩⟩

/-- On a witnessed finite kind, the attribute-route clause of II.11
    itself supplies the missing determination. No transport to the
    human's intrinsic cases is involved in this implication. -/
theorem II11DeterminationIfFiniteKind (h x : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (primary : F.N.primaryIdeaFor i h)
    (tag : F.M.ideatum i = .existence x) (actual : F.M.Exists x)
    (k : F.M.Kind) (kind : F.M.FiniteInKind k x) :
    F.M.hasDeterminateExistence x := by
  apply Classical.byContradiction
  intro undetermined
  have notFinite : ¬ F.M.FiniteDeterminate x := fun finite => undetermined finite.2.1
  obtain ⟨g,a,god,attr,route⟩ :=
    F.constitution.b11NonsingularActualObjectNeedsAttributeRoute h i x human primary tag actual notFinite
  have stable : F.M.StableInfiniteEffect x := by
    rcases route with direct | ⟨m,assigned,steady,relative⟩
    · exact EthicaPartI.Extended.I21 F.toThroughII.I g a x god attr direct
    · exact EthicaPartI.Extended.I22 F.toThroughII.I g a m x god attr assigned steady relative
  exact stable.1 k kind

end EthicaClosed.ThroughIIConstitution
