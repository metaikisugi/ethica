import Ethica.PartIII.ImaginativeEffort

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : Vocabulary N} {W : BodyMotion N} {Q : HumanBodyVocabulary W}
variable (J : ImaginationVocabulary Q)

structure AffectiveRecall where
  experienced : M.Thing → M.Thing → M.Time → Prop -- mind, affection type, time
  cue : M.Thing → M.Thing → Prop -- external object, affection type
  efficientSource : M.Thing → M.Thing → Prop -- object, affection type
  attributesExternally : M.Thing → M.Thing → M.Thing → M.Time → Prop
  appetitive : M.Thing → M.Thing → M.Time → Prop
  appetiteAware : M.Thing → M.Thing → M.Time → Prop
  b14RecallOfCueReinstatesAffect :
    ∀ h b e d x y u t o p,
      N.timeNoLater u t → J.affectAt b e o u → J.affectAt b d p u →
      cue e x → cue d y → experienced h x u → experienced h y u → experienced h x t →
      J.remembersAt h d t → experienced h y t

namespace AffectiveRecall
variable {J} (E : AffectiveRecall J)

def Desire (h x : M.Thing) (t : M.Time) : Prop :=
  E.appetitive h x t ∧ E.appetiteAware h x t

def Joy (U : ParallelPowerBridges A) (h x : M.Thing) (s t : M.Time) : Prop :=
  E.experienced h x t ∧ U.thinkingCapacity h s < U.thinkingCapacity h t

def Sadness (U : ParallelPowerBridges A) (h x : M.Thing) (s t : M.Time) : Prop :=
  E.experienced h x t ∧ U.thinkingCapacity h t < U.thinkingCapacity h s

def Love (U : ParallelPowerBridges A) (h e : M.Thing) (s t : M.Time) : Prop :=
  ∃ y, E.Joy U h y s t ∧ E.attributesExternally h e y t

def Hate (U : ParallelPowerBridges A) (h e : M.Thing) (s t : M.Time) : Prop :=
  ∃ y, E.Sadness U h y s t ∧ E.attributesExternally h e y t

theorem oneTotalCapacityCannotBothRiseAndFall (U : ParallelPowerBridges A)
    (h : M.Thing) (s t : M.Time) : ¬ (∃ x y, E.Joy U h x s t ∧ E.Sadness U h y s t) :=
  fun ⟨_,_,joy,sad⟩ => Nat.lt_asymm joy.2 sad.2
end AffectiveRecall

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val}
variable (Q : HumanBodyVocabulary W) (J : ImaginationVocabulary Q)
variable (E : AffectiveRecall J)

theorem III14 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (L : InteractionLaws W) (R : AffectionContent W)
    (K : ImaginationBridges Q J R) (As : AssociationBridges Q J)
    (h g b e d x y : S.val.val.Thing) (hum : T.val.val.human h)
    (ah : S.val.val.Exists h) (hg : S.val.val.God g)
    (body : T.val.val.Body b) (other : T.val.val.Body d) (db : T.val.val.directMindObject h b)
    (j : S.val.val.Idea) (primary : T.val.val.primaryIdeaFor j h)
    (rj : S.val.val.ideatum j = .existence b) (hb : S.val.val.FiniteDeterminate b)
    (u t : S.val.val.Time) (o p : S.val.val.Operation)
    (older : T.val.val.timeNoLater u t)
    (left : J.affectAt b e o u) (right : J.affectAt b d p u)
    (ex : E.cue e x) (dy : E.cue d y)
    (thenX : E.experienced h x u) (thenY : E.experienced h y u)
    (nowX : E.experienced h x t) (diff : e ≠ d)
    (replay : J.returnedFromTrace b e t) (unblocked : ¬ J.blocksPresence h d t) :
    E.experienced h y t := by
  have recall := EthicaPartII.Extended.II18 S T H B P F O W Q L R J K As
    h g b e d hum ah hg body other db j primary rj hb t ⟨u,o,p,left,right⟩ diff replay unblocked
  exact E.b14RecallOfCueReinstatesAffect h b e d x y u t o p older left right ex dy thenX thenY nowX recall

end Extended

variable {J}
structure AssociatedPower (E : AffectiveRecall J) where
  signedContribution : M.Thing → M.Thing → M.Time → Int
  elicitedBy : M.Thing → M.Thing → M.Thing → M.Time → Prop -- subject, cue, affect, time
  attributedThroughAssociation :
    ∀ h e x y t, E.cue e x → E.efficientSource e x → signedContribution h x t = 0 →
      E.experienced h x t → E.experienced h y t → ¬ E.efficientSource e y →
      elicitedBy h e y t
  noticeAssociatedSource :
    ∀ h e y t, elicitedBy h e y t → E.attributesExternally h e y t
  transferAlongSharedFeature :
    ∀ h e z f y t, elicitedBy h e y t → E.cue e f → E.cue z f →
      ImaginesAt Q J h z t → elicitedBy h z y t

namespace AssociatedPower
variable {E : AffectiveRecall J} (D : AssociatedPower E)

inductive Kind | joy | sadness | desire

def Benefit (h y : M.Thing) (t : M.Time) : Prop :=
  E.experienced h y t ∧ 0 < D.signedContribution h y t

def Harm (h y : M.Thing) (t : M.Time) : Prop :=
  E.experienced h y t ∧ D.signedContribution h y t < 0

def HasKind (k : Kind) (h y : M.Thing) (t : M.Time) : Prop :=
  match k with
  | .joy => D.Benefit h y t
  | .sadness => D.Harm h y t
  | .desire => E.experienced h y t ∧ E.Desire h y t

def AccidentallyElicits (h e y : M.Thing) (t : M.Time) : Prop :=
  D.elicitedBy h e y t ∧ ¬ E.efficientSource e y

def Loves (h z : M.Thing) (t : M.Time) : Prop :=
  ∃ y, D.Benefit h y t ∧ E.attributesExternally h z y t

def Hates (h z : M.Thing) (t : M.Time) : Prop :=
  ∃ y, D.Harm h y t ∧ E.attributesExternally h z y t

/-- A contribution may be read as a change of total power only when it
    accounts for the entire change. This cannot be reused for both sides
    of an ambivalent episode. -/
theorem singleContributionAgreesWithTotal (U : ParallelPowerBridges A)
    (h y : M.Thing) (s t : M.Time) (seen : E.experienced h y t)
    (single : D.signedContribution h y t =
      (↑(U.thinkingCapacity h t) : Int) - (↑(U.thinkingCapacity h s) : Int)) :
    (D.Benefit h y t ↔ E.Joy U h y s t) ∧
    (D.Harm h y t ↔ E.Sadness U h y s t) := by
  constructor
  · constructor
    · intro b
      exact ⟨seen,by have v := b.2; rw [single] at v; omega⟩
    · intro j
      exact ⟨seen,by have v := j.2; rw [single]; omega⟩
  · constructor
    · intro b
      exact ⟨seen,by have v := b.2; rw [single] at v; omega⟩
    · intro j
      exact ⟨seen,by have v := j.2; rw [single]; omega⟩

/-- A total advance is not yet an advance supplied by this one
contemplation. In the additive reading, isolate the signed
contribution of all the other effects in the same interval. -/
theorem III53JoyCriterionForAttributedAdvance (U : ParallelPowerBridges A)
    (h x : M.Thing) (s t : M.Time) (other : Int) (record : E.experienced h x t)
    (decomposition : D.signedContribution h x t + other =
      (↑(U.thinkingCapacity h t) : Int) - (↑(U.thinkingCapacity h s) : Int)) :
    D.Benefit h x t ↔ other <
      (↑(U.thinkingCapacity h t) : Int) - (↑(U.thinkingCapacity h s) : Int) := by
  change (E.experienced h x t ∧ 0 < D.signedContribution h x t) ↔ _
  constructor
  · rintro ⟨_,positive⟩
    omega
  · intro room
    exact ⟨record,by omega⟩

theorem III53JoyFromNetIncreaseWithNonpositiveOtherContributions (U : ParallelPowerBridges A)
    (h x : M.Thing) (s t : M.Time) (other : Int) (record : E.experienced h x t)
    (decomposition : D.signedContribution h x t + other =
      (↑(U.thinkingCapacity h t) : Int) - (↑(U.thinkingCapacity h s) : Int))
    (rise : U.thinkingCapacity h s < U.thinkingCapacity h t) (otherNotPositive : other ≤ 0) :
    D.Benefit h x t :=
  (D.III53JoyCriterionForAttributedAdvance U h x s t other record decomposition).mpr (by omega)

/-- Comparing strict joy contributions across two registered
intervals still needs the other contributions under the same
scale. A larger total rise is not enough by itself. -/
theorem III53StrictContributionOrderAfterOtherEffects (U : ParallelPowerBridges A)
    (h x y : M.Thing) (s t u v : M.Time) (othersX othersY : Int)
    (first : D.signedContribution h x t + othersX =
      (↑(U.thinkingCapacity h t) : Int) - (↑(U.thinkingCapacity h s) : Int))
    (second : D.signedContribution h y v + othersY =
      (↑(U.thinkingCapacity h v) : Int) - (↑(U.thinkingCapacity h u) : Int)) :
    (D.signedContribution h x t < D.signedContribution h y v) ↔
      othersY - othersX <
        ((↑(U.thinkingCapacity h v) : Int) - (↑(U.thinkingCapacity h u) : Int)) -
        ((↑(U.thinkingCapacity h t) : Int) - (↑(U.thinkingCapacity h s) : Int)) := by
  omega

theorem III15c (h z y : M.Thing) (t : M.Time)
    (ep : D.AccidentallyElicits h z y t) :
    (D.Benefit h y t → D.Loves h z t) ∧ (D.Harm h y t → D.Hates h z t) :=
  ⟨fun felt => ⟨y,felt,D.noticeAssociatedSource h z y t ep.1⟩,
   fun felt => ⟨y,felt,D.noticeAssociatedSource h z y t ep.1⟩⟩

theorem III16 (h e z f y : M.Thing) (t : M.Time)
    (ep : D.AccidentallyElicits h e y t)
    (same₁ : E.cue e f) (same₂ : E.cue z f) (image : ImaginesAt Q J h z t)
    (featureNoDirect : ¬ E.efficientSource f y) (targetNoDirect : ¬ E.efficientSource z y) :
    (D.Benefit h y t → D.Loves h z t) ∧
    (D.Harm h y t → D.Hates h z t) ∧ ¬ E.efficientSource f y := by
  have epi : D.AccidentallyElicits h z y t :=
    ⟨D.transferAlongSharedFeature h e z f y t ep.1 same₁ same₂ image,targetNoDirect⟩
  exact ⟨(D.III15c h z y t epi).1,(D.III15c h z y t epi).2,featureNoDirect⟩

theorem III17 (h e z f good bad : M.Thing) (t : M.Time)
    (ep : D.AccidentallyElicits h e good t)
    (same₁ : E.cue e f) (same₂ : E.cue z f) (image : ImaginesAt Q J h z t)
    (featureNoDirect : ¬ E.efficientSource f good) (targetNoDirect : ¬ E.efficientSource z good)
    (joy : D.Benefit h good t) (grief : D.Harm h bad t)
    (directGrief : E.efficientSource z bad) (viewedAsCause : E.attributesExternally h z bad t)
    (equalForce : D.signedContribution h good t = -(D.signedContribution h bad t)) :
    D.Loves h z t ∧ D.Hates h z t ∧ good ≠ bad ∧
      D.signedContribution h good t = -(D.signedContribution h bad t) := by
  have love := (D.III16 h e z f good t ep same₁ same₂ image featureNoDirect targetNoDirect).1 joy
  exact ⟨love,⟨bad,grief,viewedAsCause⟩,
    fun eq => targetNoDirect (eq.symm ▸ directGrief),equalForce⟩
end AssociatedPower

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val}
variable (Q : HumanBodyVocabulary W) (J : ImaginationVocabulary Q)
variable (E : AffectiveRecall J) (D : AssociatedPower E)

theorem III15 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (L : InteractionLaws W) (R : AffectionContent W)
    (K : ImaginationBridges Q J R) (As : AssociationBridges Q J)
    (h g b e d x y : S.val.val.Thing) (hum : T.val.val.human h)
    (ah : S.val.val.Exists h) (hg : S.val.val.God g)
    (body : T.val.val.Body b) (other : T.val.val.Body d) (db : T.val.val.directMindObject h b)
    (j : S.val.val.Idea) (primary : T.val.val.primaryIdeaFor j h)
    (rj : S.val.val.ideatum j = .existence b) (hb : S.val.val.FiniteDeterminate b)
    (u t : S.val.val.Time) (o p : S.val.val.Operation)
    (older : T.val.val.timeNoLater u t)
    (left : J.affectAt b e o u) (right : J.affectAt b d p u)
    (ex : E.cue e x) (dy : E.cue d y)
    (thenX : E.experienced h x u) (thenY : E.experienced h y u)
    (nowX : E.experienced h x t) (diff : e ≠ d)
    (replay : J.returnedFromTrace b e t) (unblocked : ¬ J.blocksPresence h d t)
    (k : AssociatedPower.Kind) (onlyCue : E.efficientSource e x)
    (neutral : D.signedContribution h x t = 0) (noDirect : ¬ E.efficientSource e y)
    (kindOnRecurrence : E.experienced h y t → D.HasKind k h y t) :
    D.HasKind k h y t ∧ D.AccidentallyElicits h e y t := by
  have recurs := III14 S T Q J E H B P F O L R K As h g b e d x y hum ah hg
    body other db j primary rj hb u t o p older left right ex dy thenX thenY nowX diff replay unblocked
  exact ⟨kindOnRecurrence recurs,
    D.attributedThroughAssociation h e x y t ex onlyCue neutral nowX recurs noDirect,noDirect⟩

end Extended

/-- Old co-experience and recall of the second object are compatible
    with failing to reproduce its old affect. This is a local model. -/
theorem recallWithoutAffectiveRecurrence :
    ∃ feels : Bool → Bool → Prop, ∃ recalls : Bool → Prop,
      feels false false ∧ feels true false ∧ feels false true ∧ recalls true ∧ ¬ feels true true :=
  ⟨fun which later => which = false ∨ later = false, fun _ => True,
    Or.inl rfl, Or.inr rfl, Or.inl rfl, trivial, fun p => p.elim Bool.noConfusion Bool.noConfusion⟩
/-- Distinct contributions may oppose one another without making the
    aggregate change simultaneously positive and negative. -/
theorem oppositeComponentsCanCancelInAggregate :
    ∃ joy sadness aggregate : Int, 0 < joy ∧ sadness < 0 ∧
      joy = -sadness ∧ aggregate = joy + sadness ∧ aggregate = 0 :=
  ⟨1,-1,0,by decide,by decide,by decide,by decide,rfl⟩

end EthicaPartIII
#print axioms EthicaPartIII.Extended.III14
#print axioms EthicaPartIII.Extended.III15
#print axioms EthicaPartIII.AssociatedPower.III15c
#print axioms EthicaPartIII.AssociatedPower.III16
#print axioms EthicaPartIII.AssociatedPower.III17

#print axioms EthicaPartIII.AssociatedPower.III53JoyCriterionForAttributedAdvance
#print axioms EthicaPartIII.AssociatedPower.III53JoyFromNetIncreaseWithNonpositiveOtherContributions

#print axioms EthicaPartIII.AssociatedPower.III53StrictContributionOrderAfterOtherEffects
