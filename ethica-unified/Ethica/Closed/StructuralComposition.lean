import Ethica.Closed.ConstitutivePerception

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : ThroughIIConstitution)

/-- A restricted alternative to the efficient-cause reading of II.15.
Physical parthood and the compatibility of two parts are registered
separately from productive causation. The final mereological bridge
is explicit; neither common attribute nor causal order supplies it. -/
structure StructuralComposition where
  partOf : F.M.Thing → F.M.Thing → Prop
  ideaPartOf : F.M.Idea → F.M.Idea → Prop
  describeActualPart :
    ∀ g p b, F.M.God g → partOf p b →
      p ≠ b ∧ F.M.Exists p ∧ (∃ l r, F.N.Duration p l r) ∧
      (∃ a, F.M.AttributeOf a g ∧ F.N.formalEssenceInAttribute p a) ∧
      ∃ e i, F.M.ideatum e = .essence p ∧ F.M.ideatum i = .existence p
  rootTag : ∀ g root, F.N.comprehensiveIdeaOf root g → F.M.ideatum root = .existence g
  preserveComposition :
    ∀ h b p j root e i, F.N.primaryIdeaFor j h →
      partOf p b → p ≠ b → F.M.ideatum j = .existence b →
      F.M.ideatum e = .essence p → F.M.ideatum i = .existence p →
      F.N.objectiveIncludedIn e root → F.N.ideaRepresentsTemporalExistence e p → ideaPartOf i j

theorem II15FromRegisteredConstitution (K : ContainmentBridges F.N)
    (P : StructuralComposition F) (h b g : F.M.Thing) (k : Nat)
    (hh : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (members : AtLeast F.M.Thing k (P.partOf · b)) :
    ∃ j, F.N.primaryIdeaFor j h ∧ F.M.ideatum j = .existence b ∧
      AtLeast F.M.Idea k (P.ideaPartOf · j) := by
  obtain ⟨b', j, _, _, primary, tag, _, unique, _⟩ := F.II13 h g hh actual hg
  have same := unique b own
  subst b
  obtain ⟨root,full,_,_⟩ := F.toThroughII.II03 g hg
  obtain ⟨parts,valid,distinct⟩ := members
  have one (n : Fin k) :
      ∃ i, F.M.ideatum i = .existence (parts n) ∧ P.ideaPartOf i j := by
    obtain ⟨proper,real,duration,inAttr,e,i,ess,ex⟩ := P.describeActualPart g (parts n) b' hg (valid n)
    obtain ⟨included,temporal⟩ := EthicaPartII.Extended.II08cConditional F.I F.II K
      g (parts n) root e hg full (P.rootTag g root full) ess inAttr
    exact ⟨i,ex,P.preserveComposition h b' (parts n) j root e i primary
      (valid n) proper tag ess ex included (temporal real duration)⟩
  classical
  let ideas (n : Fin k) : F.M.Idea := Classical.choose (one n)
  have spec (n : Fin k) := Classical.choose_spec (one n)
  refine ⟨j,primary,tag,ideas,fun n => (spec n).2,?_⟩
  intro m n equal
  exact distinct m n (EthicaTarget.existence.inj
    ((spec m).1.symm.trans ((congrArg F.M.ideatum equal).trans (spec n).1)))

end EthicaClosed.ThroughIIConstitution
#print axioms EthicaClosed.ThroughIIConstitution.II15FromRegisteredConstitution
