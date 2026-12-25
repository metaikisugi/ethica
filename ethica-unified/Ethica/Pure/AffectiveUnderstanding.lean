import Ethica.Pure.CommonKnowledge

namespace EthicaPure.System
variable (S : System)

/-- A positive witness to why the very idea being considered is
inadequate under II.D4; not a claim about its bearer or its effects. -/
def MissingIntrinsicMark (i : S.I.val.Idea) : Prop :=
  ∃ m, S.N.genuineIntrinsicIdeaMark m ∧ ¬ S.N.hasIntrinsicIdeaMark i m

/-- Full adequacy excludes a specific source of confusion, and any
failure of adequacy in this reading yields such a mark. -/
theorem adequateIffNoMissingIntrinsicMark (i : S.I.val.Idea) :
    PartII.AdequateIdea S.N i ↔ ¬ S.MissingIntrinsicMark i := by
  constructor
  · intro adequate
    rintro ⟨m,genuine,missing⟩
    exact missing (adequate m genuine)
  · intro noMissing m genuine
    exact Classical.byContradiction (fun missing => noMissing ⟨m,genuine,missing⟩)

/-- Preserve exact identity of the idea in the second-part definition.
This V.3 fragment excludes confusion of that idea, not bodily passion
from the mere availability of a different adequate representation. -/
theorem v03SameIdeaCannotRetainConfusion
    (episodeIdea clarifiedIdea : S.I.val.Idea) (same : episodeIdea = clarifiedIdea)
    (adequate : PartII.AdequateIdea S.N clarifiedIdea) :
    ¬ S.MissingIntrinsicMark episodeIdea := by
  subst clarifiedIdea
  exact (S.adequateIffNoMissingIntrinsicMark episodeIdea).mp adequate

/-- Making an alternative idea available does not change the causal
coordinate of the original bodily episode in this fixed scope. -/
theorem v03ASeparateIdeaDoesNotAlterPassiveStatus
    (b e : S.I.val.Thing) (original additional : S.I.val.Idea)
    (t v : S.I.val.Time) (passive : S.affect.PassiveAffect b e original t v)
    (adequate : PartII.AdequateIdea S.N additional) :
    S.affect.PassiveAffect b e original t v ∧ ¬ S.MissingIntrinsicMark additional :=
  ⟨passive, (S.adequateIffNoMissingIntrinsicMark additional).mp adequate⟩

/-- Body presented to this mind; a strictly local fragment of V.4.
One common intrinsic mark is accessible independently of whether the
entire idea or all bodily affections are accessible. -/
theorem v04OneRecognizableAspect
    (owner : S.I.val.Thing) (x : BodilyPresentation S)
    (views : BodilyPresentation S → Prop) (m : S.I.val.Idea)
    (held : S.MindView owner x) (member : views x)
    (shared : S.CommonAcross views m) (genuine : S.N.genuineIntrinsicIdeaMark m) :
    ∃ y, S.MindView owner y ∧ views y ∧
      S.N.genuineIntrinsicIdeaMark m ∧ Holds (S.PresentationMark y) (.atom m) := by
  obtain ⟨y,heldY,memberY,_⟩ := S.ii39CommonMarkOnAViewedMember owner x held member shared
  exact ⟨y,heldY,memberY,genuine,
    (S.ii40DeductionPreservesCommonContent owner y views (.atom m)
      heldY memberY (.ground shared)).2⟩

end EthicaPure.System
