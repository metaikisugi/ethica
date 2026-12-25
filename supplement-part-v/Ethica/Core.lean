import Ethica.Definitions

namespace EthicaPartI
variable (M : EthicaPartI)

def A1Text : Prop := ∀ x, M.Exists x → M.inItself x ∨ ∃ y, y ≠ x ∧ M.inThing x y
def A2Text : Prop := ∀ x, (¬ ∃ y, y ≠ x ∧ M.through x y) → M.conceivedThroughSelf x
def A3Text : Prop :=
  (∀ w c t, M.Given w c t → M.obtains w t) ∧
  (∀ w t, (¬ ∃ c, M.Given w c t) → ¬ M.obtains w t)
def A4Text : Prop :=
  ∀ c t, M.causes c t → M.dependsForKnowledge t c ∧ M.includesInKnowledge t c
def A5Text : Prop :=
  ∀ x y, ¬ M.sharesFeature x y → ¬ M.through x y ∧ ¬ M.through y x
def A6Text : Prop := ∀ i, M.isTrueIdea i → M.agreesWith i (M.ideatum i)
def A7Text : Prop := ∀ x, M.conceivableNonexistence x → ¬ M.essenceInvolvesExistence x

/-- The proof record carries source conditions only. It is not a
    second vocabulary, nor an admission of any theorem as an axiom. -/
structure CoreLaws : Prop where
  d1 : M.D1Text
  d2Cross : M.D2CrossKindText
  d3 : M.D3Text
  d5 : M.D5Text
  a1 : M.A1Text
  a2 : M.A2Text
  a3 : M.A3Text
  a4 : M.A4Text
  a5 : M.A5Text
  a6 : M.A6Text
  a7 : M.A7Text

/-- Core proofs take an interpretation satisfying the registered source
    laws. They never take another proposition's conclusion as an argument. -/
def CoreModel := {M : EthicaPartI // M.CoreLaws}

namespace Core
variable (S : CoreModel)
theorem D1 : S.val.D1Text := S.property.d1
theorem D2Cross : S.val.D2CrossKindText := S.property.d2Cross
theorem D3 : S.val.D3Text := S.property.d3
theorem D5 : S.val.D5Text := S.property.d5
theorem A1 : S.val.A1Text := S.property.a1
theorem A2 : S.val.A2Text := S.property.a2
theorem A3 : S.val.A3Text := S.property.a3
theorem A4 : S.val.A4Text := S.property.a4
theorem A5 : S.val.A5Text := S.property.a5
theorem A6 : S.val.A6Text := S.property.a6
theorem A7 : S.val.A7Text := S.property.a7
end Core
end EthicaPartI
