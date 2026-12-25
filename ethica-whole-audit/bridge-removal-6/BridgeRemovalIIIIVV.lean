import Ethica.EarlyCountermodels
import Ethica.PartIII.Conatus
import Ethica.PartIV.JudgmentAndAction
import Ethica.PartV.IntellectualLove
import Ethica.PartII.II03Exclusivity
import Ethica.PartII.InitialModel

namespace EthicaPartIII.Audit
open EthicaPartI.Audit EthicaPartII.Audit

def witnessVocabulary : Vocabulary firstII where
  causallyContributes _ _ := True
  clearFromCauseAlone _ _ := True
  effectIn _ _ := True
  isBodilyModificationOf _ _ := True
  ideaOfModification _ _ := True
  capacityAt _ t := if (show Bool from t) then 1 else 0
  supportsExercise _ _ := False
  impedesExercise _ _ := False
  bodilyChangeBetween _ _ _ := True
  preservesTrace _ _ _ _ := True
  preservesImage _ _ _ _ := True

def resistsWithoutPersistence : ConatusVocabulary witnessVocabulary where
  remainsWithin _ _ := False
  destroys c x := c = (4 : Nat) ∧ x = (3 : Nat)
  definitionAffirmsNature _ := True
  cooccursInBearer _ _ _ := False
  opposes x c := c = (4 : Nat) ∧ x = (3 : Nat)
  tendsToPersist _ := False
  effectOfActualEssence _ _ := False
  effectOfPersistence _ _ := False

/-- The actual nongod individual genuinely opposes a destroyer, not
just vacuously. The last step into positive persistence still fails. -/
theorem iii06WholeConclusionAfterDroppingPositivePersistence :
    let M := mixedExtended.val.val
    let C := resistsWithoutPersistence
    M.Exists (3 : Nat) ∧ (∀ g, M.God g → (3 : Nat) ≠ g) ∧
    (∀ x, M.Exists x → C.definitionAffirmsNature x) ∧
    (∀ x c, C.definitionAffirmsNature x → C.remainsWithin c x → ¬ C.destroys c x) ∧
    (∀ x y b, C.destroys x y → C.cooccursInBearer x y b →
      M.Exists b ∧ C.remainsWithin x b ∧ C.destroys x b) ∧
    (∀ x c, M.Exists x → C.destroys c x → ¬ C.remainsWithin c x → C.Contraries c x →
      C.opposes x c) ∧
    C.destroys (4 : Nat) (3 : Nat) ∧ C.opposes (3 : Nat) (4 : Nat) ∧
    M.God (0 : Nat) ∧ M.AttributeOf (1 : Nat) (0 : Nat) ∧
    M.expressesAttributeDeterminately (3 : Nat) (1 : Nat) ∧
    M.powerAspect (0 : Nat) = M.essenceAspect (0 : Nat) ∧
    ¬ C.tendsToPersist (3 : Nat) := by
  exact ⟨trivial,fun g hg equal => (by decide : (3 : Nat) ≠ 0) (equal.trans hg.1.1),
    fun _ _ => trivial,fun _ _ _ no => False.elim no,
    fun _ _ _ _ no => False.elim no,fun _ _ _ d _ _ => d,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,mixedGod,rfl,⟨by decide,rfl⟩,
    EthicaPartI.Extended.I34 mixedExtended (0 : Nat) mixedGod,id⟩
end EthicaPartIII.Audit

namespace EthicaPartIV.Audit
open EthicaPartI.Audit
open EthicaPartI.Audit

def differentSidesOfError : SelfMeasure EthicaPartI.Audit.blank where
  fitsActualPower k := if (show Bool from k) then 5 else 0
  selfRating k := if (show Bool from k) then 0 else 3
  eligibleComparison _ := True
  knowsPreservativeBasis _ := False
  knowsActsRationally _ := False
  weaknessRank _ := 0
  b56MaximallyMistakenMissesPracticalBasis _ _ := id
  b56LackOfBasisBlocksReflexiveKnowledge _ _ := id

/-- Keep domination on the overestimation branch, and both adjacent
SelfMeasure laws; the main IV.55 conclusion still fails. -/
theorem iv55WholeConclusionWithoutOtherDeviationBound :
    let R : SelfMeasure EthicaPartI.Audit.blank := differentSidesOfError
    (∀ k, R.eligibleComparison k → R.over k ≤ R.error (show EthicaPartI.Audit.blank.Thing from false)) ∧
    R.eligibleComparison (show EthicaPartI.Audit.blank.Thing from true) ∧
    ¬ (∀ k, R.eligibleComparison k → R.error k ≤ R.error (show EthicaPartI.Audit.blank.Thing from false)) := by
  refine ⟨?_,trivial,?_⟩
  · intro k _
    cases k <;> decide
  · intro h
    exact (by decide : ¬ differentSidesOfError.error true ≤ differentSidesOfError.error false)
      (h true trivial)
end EthicaPartIV.Audit

namespace EthicaPartV.Audit
open EthicaPartI.Audit EthicaPartII.Audit

def sourceForSameIdea : IntuitiveOrder firstII where
  divineContent _ xs := xs.length
  resolvedMode _ _ _ := True
  b24NewCognitiveAspect _ _ _ _ _ _ := Nat.lt_succ_self _
  aptitude _ _ := 0
  effortForThird _ _ := 0
  b26DeterminationCarriesAptitudeOrder _ _ _ h := h
  thirdSource _ _ _ := True
  desiresIntuitiveThrough _ _ := False
  b28AnIntuitiveGroundMustBeAdequate _ _ h := False.elim h

def groundWithoutInheritance : IntellectualLove firstII where
  mindIsFormalCauseQuaEternal _ _ := True
  contemplatesSelf _ _ := True
  fulfillmentByUnderstanding _ _ := True
  seesCauseAsEternal _ _ _ := True
  notSolelyImaginedAsPresent _ _ := True
  hasEternalGround _ := True
  eternalLoveAspect _ := False
  finitePassiveLove _ _ := False
  infinitePerfection _ := True
  intellectualInfinity _ := False
  representsRestrictedActivity _ _ _ _ := False
  directedToHumanQua _ _ _ := False

/-- Keep intuitive cognition, formal causation, the intellectual love,
and the same eternal ground. The conclusion itself is false. -/
theorem v33WholeConclusionWithoutInheritance :
    let U := sourceForSameIdea
    let L := groundWithoutInheritance
    let h : finiteAndInfinite.Thing := (3 : Nat)
    let g : finiteAndInfinite.Thing := (0 : Nat)
    U.thirdSource h () () ∧ L.mindIsFormalCauseQuaEternal h () ∧
    IntellectuallyLoves L h g () ∧
    (U.thirdSource h () () → L.mindIsFormalCauseQuaEternal h () → L.hasEternalGround ()) ∧
    ¬ L.eternalLoveAspect () :=
  ⟨trivial,trivial,⟨trivial,trivial,trivial⟩,fun _ _ => trivial,id⟩

end EthicaPartV.Audit

#print axioms EthicaPartIII.Audit.iii06WholeConclusionAfterDroppingPositivePersistence
#print axioms EthicaPartIV.Audit.iv55WholeConclusionWithoutOtherDeviationBound
#print axioms EthicaPartV.Audit.v33WholeConclusionWithoutInheritance
#print axioms EthicaPartII.Extended.II03OnlyInGodAsSubstance
#print axioms EthicaPartII.Extended.II03OnlyInGodRawUnderLocusLaw
