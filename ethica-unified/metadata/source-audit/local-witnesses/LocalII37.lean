import Ethica.Closed.FeatureAttributeSeparation

namespace EthicaOriginalLocal
open EthicaPartI EthicaPartII EthicaClosed.Audit

private def local37Available (w : Bool) (x : Nat) : Prop := w = true ∨ x = 13

def local37V : EthicaPartII.Vocabulary featureBase := { featureEpisode with
  intrinsicCaseAdmissible := fun (_ : Bool) => True
  intrinsicExists := local37Available
  intrinsicConceptAvailable := local37Available }

def local37Family (x : Nat) : Prop := occurrenceAssigned x 1

def local37Common : CommonalityVocabulary local37V where
  hasFeature (a x : Nat) := a = 116 ∧ local37Family x
  partOf (p x : Nat) := p = 112 ∧ local37Family x
  featureConceivedWhenBearerIs := by
    intro a x w shared _ concept
    change w = true ∨ x = (13 : Nat) at concept
    change w = true ∨ a = (13 : Nat)
    rcases concept with live | alt
    · exact .inl live
    · have hx : local37Family x := shared.2
      subst x
      exact False.elim ((by decide : (1 : Nat) ≠ 2) hx.2)

theorem local37D2 : local37V.D2Text := by
  classical
  intro x y
  constructor
  · intro h w hw
    have prior := h w hw
    have eq : local37Available w y ↔ local37Available w x := by
      refine ⟨?_,prior.1⟩
      intro hY
      exact Classical.byContradiction (fun hX => prior.2 hX hY)
    exact ⟨eq,eq⟩
  · intro h w hw
    have eq := (h w hw).1
    exact ⟨eq.mpr,fun no yes => no (eq.mp yes)⟩

theorem local37Shared :
    CommonInFamily local37V local37Common local37V.Body (116 : Nat) := by
  have own : ∀ x, local37V.Body x → local37Family x := by
    intro x h
    obtain ⟨_,_,a,_,_,ext,assigned,_⟩ := h
    have ea : a = (1 : Nat) := ext
    subst a
    exact assigned
  refine ⟨fun x h => ⟨rfl,own x h⟩,?_⟩
  intro x p h part
  have pp : p = (112 : Nat) := part.1
  subst p
  exact ⟨fun _ => ⟨rfl,own x h⟩,fun _ => ⟨rfl,⟨by decide,rfl⟩⟩⟩

/-- CNR 2757–2761. The proposed contradiction does not follow from
sharing through concrete whole–part incidence and II.D2 alone.
The family contains two numerically distinct wholes and a proper part;
all three have the proposed feature, whose existence and conceivability
are exactly synchronized with that of B. There is also a different
available object when B is absent, so unavailability isn't universal. -/
theorem ii37SharedPartWholeFeatureNeedNotSeparateFromSingularEssence :
    local37V.D2Text ∧
    CommonInFamily local37V local37Common local37V.Body (116 : Nat) ∧
    local37V.Body (4 : Nat) ∧ local37V.Body (108 : Nat) ∧ (4 : Nat) ≠ 108 ∧
    local37Common.partOf (112 : Nat) (4 : Nat) ∧
    local37Common.partOf (112 : Nat) (108 : Nat) ∧
    (112 : Nat) ≠ 4 ∧ (112 : Nat) ≠ 108 ∧
    (116 : Nat) ≠ 4 ∧
    local37V.intrinsicConceptAvailable true (4 : Nat) ∧
    ¬ local37V.intrinsicConceptAvailable false (4 : Nat) ∧
    local37V.intrinsicConceptAvailable false (13 : Nat) ∧
    local37V.EssentialByDoubleDependence (116 : Nat) (4 : Nat) := by
  refine ⟨local37D2,local37Shared,featureOwnBody,featureExternalBody,by decide,
    ⟨rfl,⟨by decide,rfl⟩⟩,⟨rfl,⟨by decide,rfl⟩⟩,
    by decide,by decide,by decide,.inl rfl,?_,.inr rfl,?_⟩
  · intro a
    exact a.elim (by decide) (by decide)
  · intro w _
    change (local37Available w 4 ↔ local37Available w 116) ∧
      (local37Available w 4 ↔ local37Available w 116)
    simp [local37Available]

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii37SharedPartWholeFeatureNeedNotSeparateFromSingularEssence
