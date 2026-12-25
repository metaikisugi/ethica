import Ethica.Closed.PracticalVirtue
import Ethica.PartIV.Understanding

namespace EthicaClosed.ThroughIVVirtue
variable (F : ThroughIVVirtue)

abbrev carrier := F.toThroughIIIPersistence.toThroughII.I.val.val
abbrev effort := F.toThroughIIIPersistence.conatus
abbrev core := F.toThroughIIIPersistence

/-- A foundation described by its complete operative profile, not by
an individual arbitrary witness of one of its effects. -/
def RealizesActualEssenceProfile (x : F.carrier.Thing) (profile : F.carrier.Thing → Prop) :=
  ∀ e, profile e ↔ F.effort.effectOfActualEssence x e

/-- A precise sense in which the self-preservative principle is a
unique basis: every complete profile of the actual essence coincides
extensionally with persistence. No claim of uniqueness in an arbitrary
order of conceptions follows from this restricted identity. -/
theorem IV22cProfile (x : F.carrier.Thing)
    (finite : F.carrier.FiniteDeterminate x) :
    F.RealizesActualEssenceProfile x (F.effort.effectOfPersistence x) ∧
      ∀ profile, F.RealizesActualEssenceProfile x profile →
        profile = F.effort.effectOfPersistence x := by
  have same := (F.core.III07 x finite).1
  constructor
  · exact fun e => (same e).symm
  · intro profile full
    exact funext (fun e => propext ((full e).trans (same e)))

/-- The act's living concern, operative foundation, and nonpriority
are all explicit; no particular persistence effect is supplied from
outside as a proof argument. -/
theorem IV22cForVirtue (x e : F.carrier.Thing)
    (finite : F.carrier.FiniteDeterminate x) (virtue : F.evaluation.VirtuousPower x e) :
    F.practical.desiresActualLife x ∧
      F.effort.effectOfPersistence x e ∧
      (∀ p, F.effort.effectOfPersistence x p → ¬ F.practical.priorInConception x e p) ∧
      F.practical.properUtilityBasis x e := by
  have life := F.IV21 x finite (F.practicalLaws.b22cVirtueIsAnInstanceOfLivingWell x e virtue)
  have same := (F.core.III07 x finite).1
  have eff := (same e).mp (F.practicalLaws.b22VirtueUsesThisEssence x e virtue)
  exact ⟨life,eff,fun p => F.IV22 x e p finite virtue,
    F.practicalLaws.b22cLivingDesireSuppliesUtilityBasis x e virtue life⟩

/-- A candidate basis covers all virtuous effects and contains no
effect foreign to the agent's actual essence. A candidate need
not include every intrinsic effect. -/
def IntrinsicVirtueBasis (x : F.carrier.Thing) (P : F.carrier.Thing → Prop) : Prop :=
  (∀ e, F.evaluation.VirtuousPower x e → P e) ∧
  (∀ e, P e → F.effort.effectOfActualEssence x e)

/-- Priority here is inclusion of operative coverage, not an
identification with the primitive order of conception. -/
def FirstIntrinsicVirtueBasis (x : F.carrier.Thing) (P : F.carrier.Thing → Prop) : Prop :=
  F.IntrinsicVirtueBasis x P ∧
    ∀ Q, F.IntrinsicVirtueBasis x Q → ∀ e, Q e → P e

/-- Persistence is the unique most comprehensive intrinsic basis.
The proof uses the existing account of each virtuous effect and
III.7; no exact-profile premise is imposed on competitors. -/
theorem IV22cFirstIntrinsicBasis (x : F.carrier.Thing)
    (finite : F.carrier.FiniteDeterminate x) :
    F.FirstIntrinsicVirtueBasis x (F.effort.effectOfPersistence x) ∧
      ∀ P, F.FirstIntrinsicVirtueBasis x P → P = F.effort.effectOfPersistence x := by
  have same := (F.core.III07 x finite).1
  have covers (e : F.carrier.Thing) (virtue : F.evaluation.VirtuousPower x e) :
      F.effort.effectOfPersistence x e := (F.IV22cForVirtue x e finite virtue).2.1
  have basis : F.IntrinsicVirtueBasis x (F.effort.effectOfPersistence x) :=
    ⟨covers, fun e inside => (same e).mpr inside⟩
  have first : F.FirstIntrinsicVirtueBasis x (F.effort.effectOfPersistence x) :=
    ⟨basis, fun _ legal e here => (same e).mp (legal.2 e here)⟩
  exact ⟨first, fun P other =>
    funext fun e => propext ⟨first.2 P other.1 e, other.2 _ basis e⟩⟩

/-- A proposed relation of conceptual priority on the intrinsic
candidate bases themselves. It extends strict coverage only among
such bases, and need not identify arbitrary conception orders with
coverage. It is independent of the order on individual effects. -/
structure FoundationConceptionOrder (x : F.carrier.Thing) where
  prior : (F.carrier.Thing → Prop) → (F.carrier.Thing → Prop) → Prop
  asymmetric : ∀ P Q, prior P Q → ¬ prior Q P
  strictCoverage : ∀ P Q, F.IntrinsicVirtueBasis x P → F.IntrinsicVirtueBasis x Q →
    (∀ e, Q e → P e) → (∃ e, P e ∧ ¬ Q e) → prior P Q

/-- The order premise is satisfiable: use strict inclusion of the
effects covered as one interpretation of conception priority.
This does not show Spinoza uses that order. -/
def foundationOrderByCoverage (x : F.carrier.Thing) : F.FoundationConceptionOrder x where
  prior P Q := (∀ e, Q e → P e) ∧ ∃ e, P e ∧ ¬ Q e
  asymmetric _ _ pq qp := by
    obtain ⟨e,yes,no⟩ := pq.2
    exact no (qp.1 e yes)
  strictCoverage _ _ _ _ includeQ strict := ⟨includeQ,strict⟩

/-- Under the extra order interpretation, the self-preservative
foundation is the unique admissible one with nothing prior to it.
No totality or transitivity of priority is needed. -/
theorem IV22cFirstInConception (x : F.carrier.Thing)
    (finite : F.carrier.FiniteDeterminate x) (O : F.FoundationConceptionOrder x) :
    let C := F.effort.effectOfPersistence x
    (∀ P, F.IntrinsicVirtueBasis x P → ¬ O.prior P C) ∧
      ∀ P, F.IntrinsicVirtueBasis x P →
        (∀ Q, F.IntrinsicVirtueBasis x Q → ¬ O.prior Q P) → P = C := by
  let C := F.effort.effectOfPersistence x
  obtain ⟨first,_⟩ := F.IV22cFirstIntrinsicBasis x finite
  have precedes (P : F.carrier.Thing → Prop) (legal : F.IntrinsicVirtueBasis x P)
      (diff : P ≠ C) : O.prior C P := by
    refine O.strictCoverage C P first.1 legal (first.2 P legal) ?_
    apply Classical.byContradiction
    intro no
    apply diff
    funext e
    apply propext
    exact ⟨first.2 P legal e,fun inside => Classical.byContradiction (fun absent => no ⟨e,inside,absent⟩)⟩
  constructor
  · intro P legal earlier
    by_cases eq : P = C
    · subst P
      exact O.asymmetric C C earlier earlier
    · exact O.asymmetric C P (precedes P legal eq) earlier
  · intro P legal none
    exact Classical.byContradiction (fun neq => none C first.1 (precedes P legal neq))

/-- The role of the foundation in IV.24 does not require a separate
assumption of a prior self-preservative episode. -/
theorem IV24 (x e : F.carrier.Thing) (finite : F.carrier.FiniteDeterminate x)
    (human : F.core.toThroughII.II.val.val.human x) :
    F.evaluation.VirtuousPower x e ↔ F.practical.reasonDirects x e ∧
      F.practical.livedThroughOwnPower x e ∧ F.practical.preservesThroughOwnPower x e ∧
      F.practical.properUtilityBasis x e := by
  constructor
  · intro virtue
    obtain ⟨life,preserve⟩ := F.practicalLaws.b24ThisAgencyCountsAsLivingAndPreservation x e virtue
    exact ⟨F.practicalLaws.b24AdequateProximateOriginIsRational x e virtue
      (F.practicalLaws.b24VirtueGivesAgency x e virtue),life,preserve,
      (F.IV22cForVirtue x e finite virtue).2.2.2⟩
  · intro rational
    exact ⟨human,F.practicalLaws.b23AdequateAgencySatisfiesOwnLaws x e
      (F.practicalLaws.b24RationalOriginSufficesForThisEffect x e rational.1)⟩

/-- IV.25's III.6/7 route uses the same finite subject and profile.
An outside cause of our acts is not thereby an outside final end. -/
theorem IV25 (U : EthicaPartIV.Understanding F.evaluation F.effort F.practical)
    (x e y : F.carrier.Thing) (finite : F.carrier.FiniteDeterminate x)
    (preserves : F.practical.preservesThroughOwnPower x e)
    (eff : F.effort.effectOfPersistence x e) :
    ¬ U.aimsUltimatelyOutside x e y := by
  have same := (F.core.III07 x finite).1
  exact fun goal => U.b25ForeignEndWouldNotIssueFromSameEssence x e y
    (F.core.III06 x finite) preserves goal ((same e).mpr eff)

theorem IV26 (U : EthicaPartIV.Understanding F.evaluation F.effort F.practical)
    (x y : F.carrier.Thing) (finite : F.carrier.FiniteDeterminate x)
    (useful : U.rationallyJudgesUseful x y) : U.contributesToUnderstanding x y := by
  obtain ⟨i,e,understands,related,preserves,eff⟩ :=
    U.b26RationalUsefulnessBelongsToSomePreservativeEffort x y useful
  exact Classical.byContradiction (fun lacks => F.IV25 U x e y finite preserves eff
    (U.b26InThisScopeNotContributingWouldMakeItAnUltimateEnd x y i e understands related preserves lacks))

end EthicaClosed.ThroughIVVirtue
#print axioms EthicaClosed.ThroughIVVirtue.IV22cProfile
#print axioms EthicaClosed.ThroughIVVirtue.IV22cForVirtue
#print axioms EthicaClosed.ThroughIVVirtue.IV24
#print axioms EthicaClosed.ThroughIVVirtue.IV25
#print axioms EthicaClosed.ThroughIVVirtue.IV26

#print axioms EthicaClosed.ThroughIVVirtue.IV22cFirstIntrinsicBasis

#print axioms EthicaClosed.ThroughIVVirtue.IV22cFirstInConception
