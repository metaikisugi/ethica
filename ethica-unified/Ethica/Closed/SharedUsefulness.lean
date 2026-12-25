import Ethica.Closed.HighestCognition
import Ethica.PartIV.Agreement

namespace EthicaClosed.ThroughIVAgency

variable (F : ThroughIVAgency) (A : EthicaPartIV.Agreement F.V.evaluation F.V.effort)

/-- Conditions connecting a specified operative causal chain and
an assessment with the same aspect of the same persons. -/
structure SharedUsefulnessLaws where
  changesOnFiniteChain :
    ∀ h x (o : F.M.Operation) w, F.M.isCase w →
      ∀ n : F.M.FiniteOperativeState w, n.val.1 = h →
      (∃ p, F.M.FiniteOperativePredecessor w p n) → A.atRespect h x o →
      (A.aidsPower h x o ∨ A.restrainsPower h x o) →
      ∃ p, F.M.FiniteOperativePredecessor w p n ∧ p.val.1 = x
  sharedHarmWouldDestroyItsBearerFromWithin :
    ∀ h x o, A.shares h x o → A.badAt h x o →
      ∃ y, F.M.Exists y ∧ F.V.effort.destroys x y ∧ F.V.effort.remainsWithin x y
  sameRespectGoodIsEffective :
    ∀ h x o, A.goodAt h x o → A.atRespect h x o ∧ (A.aidsPower h x o ∨ A.restrainsPower h x o)
  sharedDisagreementInThisRespectIsOpposition :
    ∀ h x o, A.shares h x o → ¬ A.agrees h x o → A.oppositeAt h x o

variable (B : SharedUsefulnessLaws F A)
include B

theorem IV29Power (g h x : F.M.Thing) (a b : F.M.Attribute) (o : F.M.Operation)
    (w : F.M.Case) (admissible : F.M.isCase w) (n : F.M.FiniteOperativeState w)
    (samePerson : n.val.1 = h) (god : F.M.God g) (ah : F.M.Exists h) (mh : F.M.Mode h)
    (ga : F.M.AttributeOf a g) (ha : F.M.ofAttribute h a) (xb : F.M.ofAttribute x b)
    (scope : A.atRespect h x o) (effect : A.aidsPower h x o ∨ A.restrainsPower h x o) :
    A.shares h x o ∧ ∃ p, F.M.FiniteOperativePredecessor w p n ∧ p.val.1 = x := by
  let S := F.V.core.toThroughII.I
  let T := F.V.core.toThroughII.II
  have earlier := EthicaPartI.Extended.I28FinitePredecessor S w admissible n
  have formal := A.b29PowerChangeUsesSameFormalAttribute g h x b o god xb effect
  have exclusive := (EthicaPartII.Extended.II06 S T g h a god ah mh ga ha).2
  have same : b = a := Classical.byContradiction (fun diff => exclusive b diff formal)
  exact ⟨A.b29OneAttributeGivesARelevantCommonRespect h x a o ha (same ▸ xb) scope,
    B.changesOnFiniteChain h x o w admissible n samePerson earlier scope effect⟩

theorem IV29 (g h x : F.M.Thing) (a b : F.M.Attribute)
    (w : F.M.Case) (admissible : F.M.isCase w) (n : F.M.FiniteOperativeState w)
    (samePerson : n.val.1 = h) (god : F.M.God g) (ah : F.M.Exists h) (mh : F.M.Mode h)
    (ga : F.M.AttributeOf a g) (ha : F.M.ofAttribute h a) (xb : F.M.ofAttribute x b) :
    (∀ o, A.atRespect h x o → (A.aidsPower h x o ∨ A.restrainsPower h x o) → A.shares h x o) ∧
      (F.V.evaluation.Good h x ∨ F.V.evaluation.Bad h x → ∃ o, A.shares h x o) := by
  have route (o : F.M.Operation) (scope : A.atRespect h x o)
      (effect : A.aidsPower h x o ∨ A.restrainsPower h x o) :=
    (F.IV29Power A B g h x a b o w admissible n samePerson god ah mh ga ha xb scope effect).1
  exact ⟨route,fun ev =>
    let ⟨o,scope,effect⟩ := A.b29EvaluationRequiresAnActualPowerChange h x ev
    ⟨o,route o scope effect⟩⟩

theorem IV30 (h x : F.M.Thing) (o : F.M.Operation) :
    (A.shares h x o → ¬ A.badAt h x o) ∧ (A.badAt h x o → A.oppositeAt h x o) := by
  constructor
  · intro share harm
    obtain ⟨y,actual,kills,inside⟩ := B.sharedHarmWouldDestroyItsBearerFromWithin h x o share harm
    exact F.V.core.III04 y x actual kills inside
  · intro harm
    obtain ⟨y,kills,transfer⟩ := A.b30HarmAtRespectMakesTheTwoPowersContrary h x o harm
    exact transfer (F.V.core.III05 x y kills)

theorem IV31 (h x : F.M.Thing) (o : F.M.Operation) (finite : F.M.FiniteDeterminate x)
    (same : A.agrees h x o) : A.goodAt h x o := by
  have notBad := (F.IV30 A B h x o).1 (A.b31AgreementSharesTheSameRespect h x o same)
  have own := A.b31OwnConatusHasRelevantPositiveWork x o (F.V.core.III06 x finite)
  have benefits := A.b31AgreementTransportsConservationAtSameRespect h x o same own
  exact Classical.byContradiction (fun notGood => A.b31NotGoodAndNotBadExcludesConservation h x o notGood notBad benefits)

theorem IV31c (g h x : F.M.Thing) (a b : F.M.Attribute) (o : F.M.Operation)
    (w : F.M.Case) (admissible : F.M.isCase w) (n : F.M.FiniteOperativeState w)
    (samePerson : n.val.1 = h) (god : F.M.God g) (ah : F.M.Exists h) (mh : F.M.Mode h)
    (ga : F.M.AttributeOf a g) (ha : F.M.ofAttribute h a) (xb : F.M.ofAttribute x b)
    (finite : F.M.FiniteDeterminate x) :
    A.goodAt h x o ↔ A.agrees h x o := by
  refine ⟨?_,F.IV31 A B h x o finite⟩
  intro good
  obtain ⟨scope,effect⟩ := B.sameRespectGoodIsEffective h x o good
  have shares := (F.IV29Power A B g h x a b o w admissible n samePerson god ah mh ga ha xb scope effect).1
  exact Classical.byContradiction (fun different =>
    A.b31cOppositeNotGoodAtSameRespect h x o (B.sharedDisagreementInThisRespectIsOpposition h x o shares different) good)

end EthicaClosed.ThroughIVAgency
