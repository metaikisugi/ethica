import Ethica.PartII.II09cII10
import Ethica.I21I22Proof

namespace EthicaPartII.Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

/-- Scoped actual/finite conclusion, not obtained by identifying
    unrestricted absolute existence with existence in an intrinsic case. -/
theorem II11 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (h : S.val.val.Thing) (hh : T.val.val.human h) (actual : S.val.val.Exists h) :
    ∃ i x, T.val.val.primaryIdeaFor i h ∧ S.val.val.Exists (T.val.val.ideaMode i) ∧
      S.val.val.ideatum i = .existence x ∧ S.val.val.FiniteDeterminate x := by
  obtain ⟨s,g,a,ess,_,hg,_,_,ga,_,det⟩ := II10c S T H h hh actual
  obtain ⟨i,hp,hi⟩ := B.b11PriorIdeasConstituteActualMind
    h s g a hh actual (T.val.property.a2 h hh) ess hg ga det
    (fun aff hAff => T.val.property.a3.1 aff h hAff)
  obtain ⟨x,rx,hx⟩ := B.b11ActualPrimaryIdeaHasExistenceIdeatum h i hp hi
  refine ⟨i,x,hp,hi,rx,?_⟩
  classical
  apply Classical.byContradiction
  intro notFinite
  obtain ⟨dg,da,hd,ha,route⟩ := B.b11NonsingularActualObjectNeedsAttributeRoute
    h i x hh hp rx hx notFinite
  have stableEffect : S.val.val.StableInfiniteEffect x := by
    rcases route with direct | ⟨m,am,stable,under⟩
    · exact EthicaPartI.Extended.I21 S dg da x hd ha direct
    · exact EthicaPartI.Extended.I22 S dg da m x hd ha am stable under
  obtain ⟨_,w,_,hw,_,absent⟩ := (T.val.property.a1 h hh).2
  exact absent (B.b11PrimaryStableInfiniteObjectSupportsIntrinsicHumanExistence h i x hp rx stableEffect w hw)

/-- II.11c's mind-part and the equality of the two descriptions of
    perception, not yet the separately stated inadequacy criterion. -/
theorem II11c (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val)
    (h : S.val.val.Thing) (hh : T.val.val.human h) (actual : S.val.val.Exists h) :
    T.val.val.partOfInfiniteIntellect h ∧
      ∀ i, T.val.val.divineIdeaQuaMind i h ↔ T.val.val.perceivesOccurrenceIdea h i := by
  obtain ⟨i,x,hp,_,rx,hx⟩ := II11 S T H B h hh actual
  have part := P.b11cPrimaryFiniteIdeaMakesMindPart h i x hp rx hx
  exact ⟨part,fun i => P.b11cQuaMindSupportsPerception h i part⟩

/-- The original argument applies once the same constitutive idea
    has been selected, not only to the existential witness of II.11. -/
theorem II12ForPrimary (H : HumanEssenceBridges T.val.val)
    (B : MindConstitutionBridges T.val.val) (P : MindPartBridges T.val.val)
    (F : FiniteIdeaBridges T.val.val) (O : ObjectOccurrenceBridges T.val.val)
    (h g x : S.val.val.Thing) (hh : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) (j : S.val.val.Idea) (hp : T.val.val.primaryIdeaFor j h)
    (rx : S.val.val.ideatum j = .existence x) (hx : S.val.val.FiniteDeterminate x)
    (o : S.val.val.Operation) (ho : T.val.val.objectOccurrence x o) :
    ∃ i, T.val.val.occurrenceRepresentedBy i x o ∧ T.val.val.perceivesOccurrenceIdea h i := by
  obtain ⟨i,p,occ,edge,rp,cause⟩ := II09cConditional S T F O g x hg hx o ho j rx
  have divine := P.b12SameObjectPredecessorFixesMindQualification
    h x o i j p hp rx occ edge rp cause
  exact ⟨i,((And.intro occ) (((II11c S T H B P h hh actual).2 i).mp divine))⟩

theorem II12 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val)
    (h g : S.val.val.Thing) (hh : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ j x, T.val.val.primaryIdeaFor j h ∧ S.val.val.ideatum j = .existence x ∧
      S.val.val.FiniteDeterminate x ∧ ∀ o, T.val.val.objectOccurrence x o →
        ∃ i, T.val.val.occurrenceRepresentedBy i x o ∧
          T.val.val.perceivesOccurrenceIdea h i := by
  obtain ⟨j,x,hp,_,rx,hx⟩ := II11 S T H B h hh actual
  refine ⟨j,x,hp,rx,hx,?_⟩
  intro o ho
  exact II12ForPrimary S T H B P F O h g x hh actual hg j hp rx hx o ho

end EthicaPartII.Extended
#print axioms EthicaPartII.Extended.II11
#print axioms EthicaPartII.Extended.II11c
#print axioms EthicaPartII.Extended.II12
