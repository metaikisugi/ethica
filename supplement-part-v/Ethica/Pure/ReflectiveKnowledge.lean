import Ethica.Pure.EmbodiedPerception

namespace EthicaPure
open EthicaPartI
variable (S : SourceModel)

/-- A second-order token refers to the formal mode of the first
idea, not to that idea's original object. No existence of such a
token is built into the definition. -/
def ReflectsMode (higher first : S.I.val.Idea) : Prop :=
  S.I.val.ideatum higher = .existence (S.N.ideaMode first)

theorem reflectionAgreesOnEqualFormalModes
    (i j k : S.I.val.Idea) (same : S.N.ideaMode i = S.N.ideaMode j) :
    ReflectsMode S k i ↔ ReflectsMode S k j := by
  unfold ReflectsMode
  rw [same]

/-- The representational distinction in II.21: reflection can identify
a formal mode; it identifies an exact first token only when the formal
mode presentation is injective on the tokens under consideration.
This is not the original numerical-identity claim about minds. -/
theorem ii21OneHigherTokenIdentifiesFirstUpToFormalMode
    (i j k : S.I.val.Idea) (left : ReflectsMode S k i) (right : ReflectsMode S k j) :
    S.N.ideaMode i = S.N.ideaMode j ∧
      ((∀ x y, S.N.ideaMode x = S.N.ideaMode y → x = y) → i = j) := by
  have modes := EthicaTarget.existence.inj (left.symm.trans right)
  exact ⟨modes,fun injective => injective i j modes⟩

/-- II.43's token-level consequence if a veridical reflection can
be found in the same mind and a transport of intrinsic marks is
given. Truth, agreement, accessibility and adequacy remain separate. -/
theorem ii43AdequacyAndAgreementOfAccessibleTrueReflection
    (h : S.I.val.Thing) (i k : S.I.val.Idea)
    (inputHeld : S.N.ideaHeldBy i h) (inputTruth : S.I.val.isTrueIdea i)
    (adequate : PartII.AdequateIdea S.N i)
    (target : ReflectsMode S k i) (reflectHeld : S.N.ideaHeldBy k h)
    (reflectTruth : S.I.val.isTrueIdea k)
    (lift : ∀ m, S.N.genuineIntrinsicIdeaMark m →
      ∃ n, S.N.genuineIntrinsicIdeaMark n ∧
        (S.N.hasIntrinsicIdeaMark i n → S.N.hasIntrinsicIdeaMark k m)) :
    S.N.ideaHeldBy i h ∧ S.I.val.agreesWith i (S.I.val.ideatum i) ∧
    ∃ j, ReflectsMode S j i ∧ S.N.ideaHeldBy j h ∧ PartII.AdequateIdea S.N j ∧
      S.I.val.agreesWith j (.existence (S.N.ideaMode i)) := by
  refine ⟨inputHeld,S.I.property.a6 i inputTruth,k,target,reflectHeld,?_,?_⟩
  · intro m genuine
    obtain ⟨n,nGenuine,transfer⟩ := lift m genuine
    exact transfer (adequate n nGenuine)
  · have agreement := S.I.property.a6 k reflectTruth
    exact target ▸ agreement

/-- The same reflection type can be presented for a true token and an
unclassified token. A rule inferring first-token truth from target
alone would therefore need more than tag equality. -/
theorem modeOnlyReflectionCannotTrackContrastingTruth
    (i j : S.I.val.Idea) (same : S.N.ideaMode i = S.N.ideaMode j)
    (trueI : S.I.val.isTrueIdea i) (notTrueJ : ¬ S.I.val.isTrueIdea j) :
    ¬ ∃ truthTest : S.I.val.Thing → Prop,
      ∀ a, truthTest (S.N.ideaMode a) ↔ S.I.val.isTrueIdea a := by
  rintro ⟨test,sound⟩
  exact notTrueJ ((sound j).mp (same ▸ (sound i).mpr trueI))

end EthicaPure
