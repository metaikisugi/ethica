import Ethica.Pure.SourceII

namespace EthicaPure

section
variable (S : EthicaPartI.CoreModel)

/-- I.1 restricted to cases where the specified substance really is
a conceptual bearer. D5 alone does not identify that substance; no
such identification is asserted globally. -/
theorem i01PriorityOfSpecifiedConceptualBearer (s x : S.val.Thing)
    (substantial : S.val.Substance s) (distinct : x ≠ s) (conceived : S.val.through x s) :
    S.val.PriorInNature s x :=
  ⟨conceived,fun backward => (S.property.d3 s).mp substantial.2 ⟨x,distinct,backward⟩⟩

/-- From D3 and D5 themselves: the subject of modal dependence cannot
also be substantial under the source interpretation. -/
theorem substantialAndModalAreDisjoint (x : S.val.Thing)
    (substantial : S.val.Substance x) : ¬ S.val.Mode x := by
  intro modal
  obtain ⟨bearer,different,_,depends⟩ := (S.property.d5 x).mp modal
  exact (S.property.d3 x).mp substantial.2 ⟨bearer,different,depends⟩

/-- When D5's actual witness happens to be substantial, I.1's priority
really follows for that very witness. No switch to an arbitrary s. -/
theorem modeHasDistinctConceptualBearer (x : S.val.Thing) (modal : S.val.Mode x) :
    ∃ s, s ≠ x ∧ S.val.inThing x s ∧ S.val.through x s ∧
      (S.val.Substance s → S.val.PriorInNature s x) := by
  obtain ⟨s,different,inS,throughS⟩ := (S.property.d5 x).mp modal
  exact ⟨s,different,inS,throughS,
    fun substantial => i01PriorityOfSpecifiedConceptualBearer S s x substantial (Ne.symm different) throughS⟩
end

section
variable (S : SourceModel)

/-- II.10 source-only reconstruction: what is present in every intrinsic
case cannot set the essence of an intrinsically contingent human.
The omitted I.7-to-intrinsic transfer is not assumed. -/
theorem ii10IntrinsicNecessaryCannotSetHumanEssence (h s : S.I.val.Thing)
    (human : S.N.human h) :
    PartII.EssentialBySetting S.N s h →
      ∃ w, S.N.intrinsicCaseAdmissible w ∧ ¬ S.N.intrinsicExists w s := by
  intro essential
  obtain ⟨_,w,_,adm,_,absent⟩ := (S.II.a1 h human).2
  exact ⟨w,adm,fun existsS => absent ((essential w adm).1 existsS)⟩

/-- The explanation-by-setting and double-dependence readings give the
same restricted result because Part II D2 explicitly connects them. -/
theorem ii10DoubleDependenceHasAbsentConstituentCase (h s : S.I.val.Thing)
    (human : S.N.human h) (essential : PartII.EssentialByDoubleDependence S.N s h) :
    ∃ w, S.N.intrinsicCaseAdmissible w ∧ ¬ S.N.intrinsicExists w s :=
  ii10IntrinsicNecessaryCannotSetHumanEssence S h s human ((S.II.d2 s h).mpr essential)
end
end EthicaPure

#print axioms EthicaPure.i01PriorityOfSpecifiedConceptualBearer
#print axioms EthicaPure.substantialAndModalAreDisjoint
#print axioms EthicaPure.modeHasDistinctConceptualBearer
#print axioms EthicaPure.ii10IntrinsicNecessaryCannotSetHumanEssence
#print axioms EthicaPure.ii10DoubleDependenceHasAbsentConstituentCase
