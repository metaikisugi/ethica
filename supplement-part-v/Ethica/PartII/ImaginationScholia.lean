import Ethica.PartII.II17II18

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M} {V : BodyMotion N}
variable (Q : HumanBodyVocabulary V) (J : ImaginationVocabulary Q)

/-- II.17s images need not be pictures. The affection, not a visual
    likeness or the external object, is what the definition calls image. -/
def BodilyImage (h b e : M.Thing) (o : M.Operation) (t : M.Time) : Prop :=
  J.affectAt b e o t ∧
    ∃ i, N.occurrenceRepresentedBy i b o ∧ J.presentsAsHere h e i t

/-- Operationally separates presentation from the missing corrective
    awareness. This is not a criterion of all error in the Ethics. -/
def NoCorrectionForAbsentImage (knowsAbsent : M.Thing → M.Thing → M.Time → Prop)
    (h e : M.Thing) (t : M.Time) : Prop :=
  ImaginesAt Q J h e t ∧ ¬ M.existsAtTime M.actualCase t e ∧ ¬ knowsAbsent h e t

theorem imageTogetherWithKnowledgeOfAbsenceNotErrorOfThatKind
    (knowsAbsent : M.Thing → M.Thing → M.Time → Prop)
    (h e : M.Thing) (t : M.Time) (correct : knowsAbsent h e t) :
    ¬ NoCorrectionForAbsentImage Q J knowsAbsent h e t :=
  fun allegedError => allegedError.2.2 correct

/-- II.18s: bodily association is indexed by the individual and
    requires ideas that involve external natures. The intellectual
    order is a distinct coordinate, not simply the memory relation. -/
def MemoryLink (C : AffectionContent V)
    (bodilyOrder : M.Thing → M.Idea → M.Idea → Prop)
    (h b : M.Thing) (i j : M.Idea) : Prop :=
  N.directMindObject h b ∧ bodilyOrder h i j ∧
    (∃ x, x ≠ b ∧ C.ideaInvolvesBodyNature i x) ∧
    (∃ y, y ≠ b ∧ C.ideaInvolvesBodyNature j y)

/-- Sharing one intellectual order cannot by itself enforce a shared
    order of association in subjects with different bodily histories. -/
theorem sharedIntellectualOrderAllowsDifferentAssociations :
    ∃ intellectual : Bool → Bool → Prop,
    ∃ byBody : Bool → Bool → Bool → Prop,
      intellectual false true ∧ byBody false false true ∧ ¬ byBody true false true :=
  ⟨fun x y => x = false ∧ y = true,fun person x y => person = false ∧ x = false ∧ y = true,
    ⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩

end EthicaPartII
