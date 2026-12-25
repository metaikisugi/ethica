import Ethica.Pure.ReflectiveKnowledge

namespace EthicaPure
open EthicaPartI
variable (S : SourceModel)

/-- The target of a formal cause of an idea is the existence of its
formal mode. The object presented in the idea does not change this
target, and no cause under a second attribute is excluded by A4. -/
theorem ii05KnowledgeOfActualCauseConcernsFormalTarget
    (i : S.I.val.Idea) (g object : S.I.val.Thing)
    (objectTag : S.I.val.ideatum i = .existence object)
    (different : S.N.ideaMode i ≠ object)
    (cause : S.I.val.causes g (.existence (S.N.ideaMode i))) :
    (.existence (S.N.ideaMode i) : EthicaTarget S.I.val.Thing S.I.val.Operation) ≠ S.I.val.ideatum i ∧
    S.I.val.dependsForKnowledge (.existence (S.N.ideaMode i)) g ∧
    S.I.val.includesInKnowledge (.existence (S.N.ideaMode i)) g := by
  exact ⟨fun same => different (EthicaTarget.existence.inj (same.trans objectTag)),
    S.I.property.a4 g _ cause⟩

end EthicaPure
