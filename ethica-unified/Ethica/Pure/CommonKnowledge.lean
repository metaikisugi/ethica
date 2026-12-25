import Ethica.Pure.ParallelOrder

namespace EthicaPure.System
variable (S : System)

/-- A view records the features of the images actually available at this mind.
The index of an intrinsic mark uses D4's idea type, but the view is not
identified with an arbitrary idea token. -/
def PresentationMark (x : BodilyPresentation S) (m : S.I.val.Idea) : Prop :=
  S.N.hasIntrinsicIdeaMark x.idea m

def MindView (owner : S.I.val.Thing) (x : BodilyPresentation S) : Prop :=
  S.N.ideaHeldBy x.idea owner

def CommonAcross (views : BodilyPresentation S → Prop) (m : S.I.val.Idea) : Prop :=
  ∀ x, views x → S.PresentationMark x m

/-- Objectual commonality and epistemic access are separate premises.
An observed image carries any mark already shared by all images in its
group. We neither infer that a bodily property is such a mark nor
identify an isolated mark with D4 adequacy of an entire token. -/
theorem ii39CommonMarkOnAViewedMember
    {views : BodilyPresentation S → Prop} {m : S.I.val.Idea}
    (owner : S.I.val.Thing) (x : BodilyPresentation S)
    (held : S.MindView owner x) (member : views x)
    (common : S.CommonAcross views m) :
    ∃ y, S.MindView owner y ∧ views y ∧ S.PresentationMark y m :=
  ⟨x, held, member, common x member⟩

/-- Finite fragment of the preserved content, interpreted compositionally. -/
inductive Content (Mark : Type u) where
  | atom : Mark → Content Mark
  | both : Content Mark → Content Mark → Content Mark

def Holds {Mark : Type u} (P : Mark → Prop) : Content Mark → Prop
  | .atom m => P m
  | .both p q => Holds P p ∧ Holds P q

/-- A formal consequence calculus with no rule for mere temporal succession. -/
inductive Deduce {Mark : Type u} (P : Mark → Prop) : Content Mark → Prop where
  | ground {m} : P m → Deduce P (.atom m)
  | introAnd {p q} : Deduce P p → Deduce P q → Deduce P (.both p q)
  | left {p q} : Deduce P (.both p q) → Deduce P p
  | right {p q} : Deduce P (.both p q) → Deduce P q

theorem sound {Mark : Type u} {P Q : Mark → Prop} {f : Content Mark}
    (transfer : ∀ m, P m → Q m) (derived : Deduce P f) : Holds Q f := by
  induction derived with
  | ground h => exact transfer _ h
  | introAnd _ _ ih jh => exact ⟨ih,jh⟩
  | left _ ih => exact ih.1
  | right _ ih => exact ih.2

/-- Any proof by conjunction introduction/elimination from the common marks
continues to hold in every available member's image. This is a content-level
reconstruction of II.40, not adequacy closure for all causal idea tokens. -/
theorem ii40DeductionPreservesCommonContent
    (owner : S.I.val.Thing) (x : BodilyPresentation S)
    (views : BodilyPresentation S → Prop) (f : Content S.I.val.Idea)
    (held : S.MindView owner x) (member : views x)
    (derived : Deduce (S.CommonAcross views) f) :
    S.MindView owner x ∧ Holds (S.PresentationMark x) f :=
  ⟨held, sound (fun _ hm => hm x member) derived⟩

/-- A single positive mark does not force all intrinsic marks:
mark false is available and mark true is a genuine counterexample. -/
theorem positiveMarkDoesNotEnsureAllMarks :
    (fun m : Bool => m = false) false ∧
      ¬ (∀ m : Bool, True → m = false) := by
  refine ⟨rfl, ?_⟩
  intro full
  have broken : true = false := full true trivial
  cases broken

end EthicaPure.System
