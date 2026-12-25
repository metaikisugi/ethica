import Ethica.PartIII.Variation

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W}
variable {J : ImaginationVocabulary Q} {E : AffectiveRecall J} {D : AssociatedPower E}
variable (J : ImaginationVocabulary Q)

structure AttentionBridges where
  uniqueNoTransition : M.Thing → M.Thing → M.Time → Prop
  dwell : M.Thing → M.Thing → M.Time → Nat
  b52RecalledOtherShiftsAttention :
    ∀ h e d t, e ≠ d → J.remembersAt h d t → ImaginesAt Q J h e t →
      ∀ z, uniqueNoTransition h z t → dwell h e t < dwell h z t

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} (Q : HumanBodyVocabulary W) (J : ImaginationVocabulary Q)
variable (A : AttentionBridges J)

theorem III52 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (L : InteractionLaws W) (R : AffectionContent W)
    (K : ImaginationBridges Q J R) (As : AssociationBridges Q J)
    (h g b e d z : S.val.val.Thing) (hum : T.val.val.human h)
    (ah : S.val.val.Exists h) (hg : S.val.val.God g)
    (body : T.val.val.Body b) (other : T.val.val.Body d) (db : T.val.val.directMindObject h b)
    (j : S.val.val.Idea) (primary : T.val.val.primaryIdeaFor j h)
    (rj : S.val.val.ideatum j = .existence b) (hb : S.val.val.FiniteDeterminate b)
    (t : S.val.val.Time) (paired : LearnedTogether Q J b e d) (diff : e ≠ d)
    (replay : J.returnedFromTrace b e t) (unblocked : ¬ J.blocksPresence h d t)
    (firstImage : ImaginesAt Q J h e t) (singular : A.uniqueNoTransition h z t) :
    A.dwell h e t < A.dwell h z t :=
  A.b52RecalledOtherShiftsAttention h e d t diff
    (EthicaPartII.Extended.II18 S T H B P F O W Q L R J K As
      h g b e d hum ah hg body other db j primary rj hb t paired diff replay unblocked)
    firstImage z singular

end Extended

structure SelfReflection (D : AssociatedPower E) where
  contemplatesPower : M.Thing → M.Thing → Nat → M.Time → Prop
  b53SelfRecognitionAsActiveAdvance :
    ∀ h x n t, contemplatesPower h x n t → E.experienced h x t ∧ 0 < D.signedContribution h x t
  b53GreaterDistinctnessStrengthensAdvance :
    ∀ h x y m n t, m < n → contemplatesPower h x m t → contemplatesPower h y n t →
      D.signedContribution h x t < D.signedContribution h y t

namespace SelfReflection
variable {D : AssociatedPower E} (A : SelfReflection D)
theorem III53 (h x y : M.Thing) (m n : Nat) (t : M.Time) (clearer : m < n)
    (f : A.contemplatesPower h x m t) (g : A.contemplatesPower h y n t) :
    D.Benefit h x t ∧ D.Benefit h y t ∧ D.signedContribution h x t < D.signedContribution h y t :=
  ⟨A.b53SelfRecognitionAsActiveAdvance h x m t f,A.b53SelfRecognitionAsActiveAdvance h y n t g,
    A.b53GreaterDistinctnessStrengthensAdvance h x y m n t clearer f g⟩
end SelfReflection

structure SelectiveImagination {A₀ : Vocabulary N} (D : AssociatedPower E) (C : ConatusVocabulary A₀) where
  triesThroughOwnNature : M.Thing → M.Thing → M.Time → Prop
  affirmsPower : M.Thing → M.Thing → M.Time → Prop
  picturesImpotence : M.Thing → M.Thing → M.Time → Prop
  inhibited : M.Thing → M.Thing → M.Thing → M.Time → Prop
  b54WhatOwnNatureTriesAffirmsPower :
    ∀ h x t, C.SameOperativeProfile h → triesThroughOwnNature h x t → affirmsPower h x t
  b55ImpotenceHasObstructedEffort :
    ∀ h y t, picturesImpotence h y t → ∃ x, triesThroughOwnNature h x t ∧ inhibited h x y t
  b55ObstructedPositiveEffortIsSadness :
    ∀ h x y t, affirmsPower h x t → inhibited h x y t → D.Harm h y t

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}
variable {A₀ : Vocabulary T.val.val} (C : ConatusVocabulary A₀)
variable (B : C.ConatusBridges) (X : SelectiveImagination D C)

include B
theorem III54 (h x : S.val.val.Thing) (t : S.val.val.Time)
    (actual : S.val.val.Exists h) (finite : ∀ g, S.val.val.God g → h ≠ g)
    (effort : X.triesThroughOwnNature h x t) : X.affirmsPower h x t :=
  X.b54WhatOwnNatureTriesAffirmsPower h x t (III07 S T C B h actual finite).1 effort

theorem III55 (h y : S.val.val.Thing) (t : S.val.val.Time)
    (actual : S.val.val.Exists h) (finite : ∀ g, S.val.val.God g → h ≠ g)
    (picture : X.picturesImpotence h y t) : D.Harm h y t := by
  obtain ⟨x,tries,blocked⟩ := X.b55ImpotenceHasObstructedEffort h y t picture
  exact X.b55ObstructedPositiveEffortIsSadness h x y t (III54 S T C B X h x t actual finite tries) blocked
end Extended

/-- Having evidence about an object's nature and distinguishing its
    affective species are independent requirements. -/
structure SpeciesAudit (ObjectKind AffectSpecies : Type) where
  generates : ObjectKind → AffectSpecies
  classifies : AffectSpecies → ObjectKind
  retainsObject : ∀ x, classifies (generates x) = x
  noExtraSpeciesInThisScope : ∀ y, generates (classifies y) = y

theorem III56 {Obj Aff : Type} (A : SpeciesAudit Obj Aff) :
    (∀ x y, A.generates x = A.generates y → x = y) ∧
    (∀ y, ∃ x, A.generates x = y) :=
  ⟨fun x y eq => (A.retainsObject x).symm.trans ((congrArg A.classifies eq).trans (A.retainsObject y)),
   fun y => ⟨A.classifies y,A.noExtraSpeciesInThisScope y⟩⟩

theorem distinctObjectsCanCollapseUnderAffectClassifier :
    ∃ f : Bool → Unit, false ≠ true ∧ f false = f true :=
  ⟨fun _ => (),Bool.noConfusion,rfl⟩

theorem passiveImpotenceCompatibleWithPositiveEffort :
    ∃ tried affirmed blocked pictured : Bool → Prop,
      (∀ x, tried x → affirmed x) ∧ tried true ∧ blocked true ∧ pictured false ∧ ¬ affirmed false :=
  ⟨fun x => x = true,fun x => x = true,fun _ => True,fun x => x = false,
    fun _ p => p,rfl,trivial,rfl,Bool.noConfusion⟩

end EthicaPartIII
#print axioms EthicaPartIII.Extended.III52
#print axioms EthicaPartIII.SelfReflection.III53
#print axioms EthicaPartIII.Extended.III54
#print axioms EthicaPartIII.Extended.III55
#print axioms EthicaPartIII.III56
