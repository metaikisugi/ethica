import Ethica.Closed.PracticalAgency

namespace EthicaClosed

/-- Comparisons rather than a numerical measure of mind or reality.
Weak order comparison is a substantive reading; without it,
a reverse implication need not follow from a monotone operation. -/
structure ComparisonOfPerfection (X : Type u) where
  lessPerfect : X → X → Prop
  lessActive : X → X → Prop
  lessPassive : X → X → Prop
  equivalentPerfection : X → X → Prop
  activityAsymmetric : ∀ x y, lessActive x y → ¬ lessActive y x
  comparativeCases : ∀ x y, lessPerfect x y ∨ equivalentPerfection x y ∨ lessPerfect y x
  increaseActivity : ∀ x y, lessPerfect x y → lessActive x y
  decreasePassivity : ∀ x y, lessPerfect x y → lessPassive y x
  unchangedCannotIncrease : ∀ x y, equivalentPerfection x y → ¬ lessActive x y

theorem ComparisonOfPerfection.V40 {X : Type u} (R : ComparisonOfPerfection X) (x y : X) :
    (R.lessPerfect x y → R.lessActive x y ∧ R.lessPassive y x) ∧
    (R.lessActive x y → R.lessPerfect x y) := by
  refine ⟨fun better => ⟨R.increaseActivity x y better,R.decreasePassivity x y better⟩,?_⟩
  intro more
  rcases R.comparativeCases x y with clearer | ties | otherwise
  · exact clearer
  · exact (R.unchangedCannotIncrease x y ties more).elim
  · exact (R.activityAsymmetric x y more (R.increaseActivity y x otherwise)).elim

namespace ThroughIVVirtue
variable (F : ThroughIVVirtue)

/-- The Fourth Part characterization does not take knowledge of
mental eternity as an input. We record the same claim under either
epistemic flag, not an inference that the mind can cease to exist. -/
def PriorityOnRationalGround (h e : F.carrier.Thing) (_knowsEternal : Bool) : Prop :=
  F.practical.reasonDirects h e ∧ F.practical.livedThroughOwnPower h e ∧
    F.practical.preservesThroughOwnPower h e ∧ F.practical.properUtilityBasis h e

theorem V41OnVirtuousAct (h e : F.carrier.Thing) (human : F.core.toThroughII.II.val.val.human h)
    (finite : F.carrier.FiniteDeterminate h) (virtue : F.evaluation.VirtuousPower h e) :
    F.PriorityOnRationalGround h e false ∧ F.PriorityOnRationalGround h e true := by
  have rational := (F.IV24 h e finite human).mp virtue
  exact ⟨rational,rational⟩

end ThroughIVVirtue
end EthicaClosed
#print axioms EthicaClosed.ComparisonOfPerfection.V40
#print axioms EthicaClosed.ThroughIVVirtue.V41OnVirtuousAct

namespace EthicaClosed.ThroughIIIAgency
variable (F : ThroughIIIAgency)

/-- Every comparison concerns located effects only. An unmatched effect or
an adequate idea that is not a cause need not enter either profile. -/
structure ComparedMentalEffects where
  includes : F.M.Thing → F.M.Thing → Prop
  locates : ∀ h e, includes h e → ∃ i,
    F.N.perceivesOccurrenceIdea h i ∧ F.agency.causedThroughIdea h i e

def ComparedMentalEffects.adequateOrigin {F : ThroughIIIAgency} (C : ComparedMentalEffects F)
    (h e : F.M.Thing) : Prop :=
  C.includes h e ∧ ∃ i, F.N.perceivesOccurrenceIdea h i ∧
    F.agency.causedThroughIdea h i e ∧ F.N.AdequateIdea i

def ComparedMentalEffects.inadequateOrigin {F : ThroughIIIAgency} (C : ComparedMentalEffects F)
    (h e : F.M.Thing) : Prop :=
  C.includes h e ∧ ∃ i, F.N.perceivesOccurrenceIdea h i ∧
    F.agency.causedThroughIdea h i e ∧ ¬ F.N.AdequateIdea i

def StrictlyIncludesProfile (p q : F.M.Thing → Prop) : Prop :=
  (∀ e, p e → q e) ∧ ∃ e, q e ∧ ¬ p e

theorem strictlyIncludesProfileCongr
    {p q p' q' : F.M.Thing → Prop}
    (pEq : ∀ e, p e ↔ p' e) (qEq : ∀ e, q e ↔ q' e) :
    F.StrictlyIncludesProfile p q ↔ F.StrictlyIncludesProfile p' q' := by
  constructor
  · rintro ⟨le, e, he, no⟩
    exact ⟨fun e pe => (qEq e).mp (le e ((pEq e).mpr pe)),
      e, (qEq e).mp he, fun yes => no ((pEq e).mpr yes)⟩
  · rintro ⟨le, e, he, no⟩
    exact ⟨fun e pe => (qEq e).mpr (le e ((pEq e).mp pe)),
      e, (qEq e).mpr he, fun yes => no ((pEq e).mp yes)⟩

theorem ComparedMentalEffects.classifies {F : ThroughIIIAgency}
    (C : ComparedMentalEffects F) (h : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) :
    (∀ e, (C.includes h e ∧ F.layer.affect.Acts h e) ↔ C.adequateOrigin h e) ∧
    (∀ e, (C.includes h e ∧ F.layer.affect.Suffers h e) ↔ C.inadequateOrigin h e) := by
  constructor
  · intro e
    constructor
    · rintro ⟨member, act⟩
      exact ⟨member, (F.III03Located h e human actual (C.locates h e member)).1 act⟩
    · rintro ⟨member, i, seen, source, adequate⟩
      exact ⟨member, ((F.III01 h i human actual seen).2 e source).1 adequate⟩
  · intro e
    constructor
    · rintro ⟨member, pass⟩
      exact ⟨member, (F.III03Located h e human actual (C.locates h e member)).2 pass⟩
    · rintro ⟨member, i, seen, source, inadequate⟩
      exact ⟨member, ((F.III01 h i human actual seen).2 e source).2 inadequate⟩

/-- One located effect of the same subject cannot have both of
    the opposed classifications. This does not compare two subjects. -/
theorem V40LocatedOriginsDisjoint (C : ComparedMentalEffects F) (h e : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h)
    (adequate : C.adequateOrigin h e) : ¬ C.inadequateOrigin h e := by
  have split := C.classifies h human actual
  have active := ((split.1 e).mpr adequate).2
  intro inadequate
  have passive := ((split.2 e).mpr inadequate).2
  exact passive.2.2 active.2.2

/-- V.40's conceptual bridge is kept separate from III.3's
classification. Greater perfection need not be defined as activity. -/
structure PerfectionFromLocatedIdeas (C : ComparedMentalEffects F) where
  lessPerfect : F.M.Thing → F.M.Thing → Prop
  adequacyComparison : ∀ x y, lessPerfect x y ↔
    F.StrictlyIncludesProfile (C.adequateOrigin x) (C.adequateOrigin y)
  lessInadequate : ∀ x y, lessPerfect x y →
    F.StrictlyIncludesProfile (C.inadequateOrigin y) (C.inadequateOrigin x)

theorem V40WithLocatedEffects (C : ComparedMentalEffects F) (P : PerfectionFromLocatedIdeas F C)
    (x y : F.M.Thing) (hx : F.N.human x) (hy : F.N.human y)
    (ex : F.M.Exists x) (ey : F.M.Exists y) :
    (P.lessPerfect x y ↔ F.StrictlyIncludesProfile
      (fun e => C.includes x e ∧ F.layer.affect.Acts x e)
      (fun e => C.includes y e ∧ F.layer.affect.Acts y e)) ∧
    (P.lessPerfect x y → F.StrictlyIncludesProfile
      (fun e => C.includes y e ∧ F.layer.affect.Suffers y e)
      (fun e => C.includes x e ∧ F.layer.affect.Suffers x e)) := by
  have xSplit := C.classifies x hx ex
  have ySplit := C.classifies y hy ey
  exact ⟨(P.adequacyComparison x y).trans
    (F.strictlyIncludesProfileCongr xSplit.1 ySplit.1).symm,
    fun order => (F.strictlyIncludesProfileCongr ySplit.2 xSplit.2).mpr
      (P.lessInadequate x y order)⟩

end EthicaClosed.ThroughIIIAgency

#print axioms EthicaClosed.ThroughIIIAgency.V40WithLocatedEffects

namespace EthicaClosed.ThroughIIIAgency
variable (F : ThroughIIIAgency)

/-- False and true index two delimited parts of the same mind, not
two people: imagination and intellect, respectively. -/
structure ComparedPartsOfMind (h : F.M.Thing) where
  effectInPart : Bool → F.M.Thing → Prop
  comparison : ComparisonOfPerfection Bool
  lowerActiveByProfile : ∀ p q, F.StrictlyIncludesProfile
      (fun e => effectInPart p e ∧ F.layer.affect.Acts h e)
      (fun e => effectInPart q e ∧ F.layer.affect.Acts h e) →
    comparison.lessActive p q
  imaginedHasInadequateOrigin : ∀ e, effectInPart false e → ∃ i,
    F.N.perceivesOccurrenceIdea h i ∧ F.agency.causedThroughIdea h i e ∧
      ¬ F.N.AdequateIdea i
  intellectualHasAdequateEffect : ∃ e i, effectInPart true e ∧
    F.N.perceivesOccurrenceIdea h i ∧ F.agency.causedThroughIdea h i e ∧
      F.N.AdequateIdea i

/-- Scoped route for the intellectual/imaginative contrast in V.40c.
Neither eternity nor destruction of a part is inferred from the flags. -/
theorem V40cFromPartEffects (h : F.M.Thing) (human : F.N.human h)
    (actual : F.M.Exists h) (P : ComparedPartsOfMind F h) :
    P.comparison.lessPerfect false true := by
  have noActive (e : F.M.Thing) (imagined : P.effectInPart false e)
      (active : F.layer.affect.Acts h e) : False := by
    obtain ⟨i, seen, fromIdea, inadequate⟩ := P.imaginedHasInadequateOrigin e imagined
    have passive := ((F.III01 h i human actual seen).2 e fromIdea).2 inadequate
    exact F.layer.affect.actionAndPassionCannotBeSameEffectInSameScope h e active passive
  obtain ⟨e, j, intellect, seen, fromIdea, adequate⟩ := P.intellectualHasAdequateEffect
  have active := ((F.III01 h j human actual seen).2 e fromIdea).1 adequate
  have order := P.lowerActiveByProfile false true ⟨
    fun z hz => (noActive z hz.1 hz.2).elim,
    e, ⟨intellect,active⟩, fun hi => noActive e hi.1 hi.2⟩
  exact (P.comparison.V40 false true).2 order

end EthicaClosed.ThroughIIIAgency

#print axioms EthicaClosed.ThroughIIIAgency.V40cFromPartEffects

namespace EthicaClosed.ThroughIVVirtue
variable (F : ThroughIVVirtue)

/-- Environments can differ in their assurance about eternity and
in which practical grounds are available. Priority is not a definition
which discards an epistemic argument. -/
structure PracticalEvidenceContext where
  Context : Type
  knowsEternity : Context → F.carrier.Thing → Prop
  hasUtilityReason : Context → F.carrier.Thing → F.carrier.Thing → Prop
  givesPriority : Context → F.carrier.Thing → F.carrier.Thing → Prop
  prioritizesFromRetainedGround :
    ∀ c h e, hasUtilityReason c h e → F.practical.reasonDirects h e →
      F.practical.preservesThroughOwnPower h e → F.effort.effectOfPersistence h e →
      F.practical.properUtilityBasis h e → givesPriority c h e

/-- The reasons for this act and the availability of those reasons
    are separate. Knowledge of eternity is not an input. -/
theorem V41PriorityFromAvailableUtility (P : PracticalEvidenceContext F)
    (h e : F.carrier.Thing) (human : F.core.toThroughII.II.val.val.human h)
    (finite : F.carrier.FiniteDeterminate h) (virtue : F.evaluation.VirtuousPower h e) :
    F.effort.effectOfPersistence h e ∧ F.practical.properUtilityBasis h e ∧
      ∀ c, P.hasUtilityReason c h e → P.givesPriority c h e := by
  obtain ⟨_,sameEffort,_,utility⟩ := F.IV22cForVirtue h e finite virtue
  obtain ⟨reason,_,preserves,_⟩ := (F.IV24 h e finite human).mp virtue
  exact ⟨sameEffort,utility,fun c retained =>
    P.prioritizesFromRetainedGround c h e retained reason preserves sameEffort utility⟩

/-- The same act retains its reason in both epistemic cases provided
both still have access to the practical ground. Contexts are genuinely
distinguished by knowledge of eternity, not by existence after death. -/
theorem V41FromRetainedGrounds (P : PracticalEvidenceContext F)
    (h e : F.carrier.Thing) (human : F.core.toThroughII.II.val.val.human h)
    (finite : F.carrier.FiniteDeterminate h) (virtue : F.evaluation.VirtuousPower h e)
    (before after : P.Context) (limited : ¬ P.knowsEternity before h)
    (assured : P.knowsEternity after h)
    (beforeGround : P.hasUtilityReason before h e)
    (afterGround : P.hasUtilityReason after h e) :
    before ≠ after ∧ F.effort.effectOfPersistence h e ∧
      F.practical.properUtilityBasis h e ∧
      P.givesPriority before h e ∧ P.givesPriority after h e := by
  obtain ⟨sameEffort,utility,inCase⟩ := F.V41PriorityFromAvailableUtility P h e human finite virtue
  exact ⟨fun eq => limited (eq.symm ▸ assured),sameEffort,utility,
    inCase before beforeGround,inCase after afterGround⟩

/-- Assurance does not create access to the practical ground. Keeping
priority a real contextual predicate permits this nonvacuous example. -/
def contrastingPracticalEvidence : PracticalEvidenceContext F where
  Context := Bool
  knowsEternity c _ := c = true
  hasUtilityReason c _ _ := c = true
  givesPriority c _ _ := c = true
  prioritizesFromRetainedGround _ _ _ retained _ _ _ _ := retained

theorem practicalAccessIsNotForcedByIgnorance (h e : F.carrier.Thing) :
    ¬ F.contrastingPracticalEvidence.knowsEternity false h ∧
      F.contrastingPracticalEvidence.knowsEternity true h ∧
      F.contrastingPracticalEvidence.hasUtilityReason true h e ∧
      F.contrastingPracticalEvidence.givesPriority true h e ∧
      ¬ F.contrastingPracticalEvidence.givesPriority false h e := by
  exact ⟨Bool.noConfusion,rfl,rfl,rfl,Bool.noConfusion⟩

end EthicaClosed.ThroughIVVirtue

#print axioms EthicaClosed.ThroughIVVirtue.V41FromRetainedGrounds
#print axioms EthicaClosed.ThroughIVVirtue.practicalAccessIsNotForcedByIgnorance
