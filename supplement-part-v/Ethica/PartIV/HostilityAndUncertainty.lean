import Ethica.PartIV.Excess

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : Vocabulary A}

structure Hostility (V : Vocabulary A) where
  hatesPerson : M.Thing → M.Thing → Prop
  aimsHarm : M.Thing → M.Thing → M.Thing → Prop
  followsFromHate : M.Thing → M.Thing → M.Thing → Prop
  relatedAffect : M.Thing → M.Thing → M.Thing → Prop
  intrinsicGood : M.Thing → M.Thing → Prop
  inCivicOrder : M.Thing → Prop
  dishonorable : M.Thing → M.Thing → Prop
  unjustInOrder : M.Thing → M.Thing → Prop
  rationallyActs : M.Thing → Prop
  generosityAvailable : M.Thing → M.Thing → Prop
  strivesForGenerosity : M.Thing → M.Thing → Prop
  b46ChoosesFeasibleNonRetaliation : ∀ h k e,
    rationallyActs h → generosityAvailable h k → relatedAffect h k e → ¬ intrinsicGood h e →
    strivesForGenerosity h k
  b45HateAimsAtHarmToTheSamePerson : ∀ h k, hatesPerson h k → N.human k → ∃ e, aimsHarm h k e
  b45HarmingTheOtherDisqualifiesHateItself :
    ∀ h k e, hatesPerson h k → aimsHarm h k e → ¬ intrinsicGood h k
  b45c1FamilySharesHarmfulAim : ∀ h k e, relatedAffect h k e → N.human k → hatesPerson h k ∧ aimsHarm h k e
  b45c1HateEvaluationTransfersToSameAffect :
    ∀ h k e, relatedAffect h k e → ¬ intrinsicGood h k → aimsHarm h k e → ¬ intrinsicGood h e
  b45c2CivilCriteriaApplyToSameAim : ∀ h k e, inCivicOrder h → followsFromHate h k e →
    aimsHarm h k e → dishonorable h e ∧ unjustInOrder h e

theorem IV45 (H : Hostility V) (h k : M.Thing) (human : N.human k)
    (hate : H.hatesPerson h k) : ¬ H.intrinsicGood h k := by
  obtain ⟨e,aim⟩ := H.b45HateAimsAtHarmToTheSamePerson h k hate human
  exact H.b45HarmingTheOtherDisqualifiesHateItself h k e hate aim

theorem IV45c1 (H : Hostility V) (h k e : M.Thing) (human : N.human k)
    (related : H.relatedAffect h k e) : ¬ H.intrinsicGood h e := by
  obtain ⟨base,aim⟩ := H.b45c1FamilySharesHarmfulAim h k e related human
  exact H.b45c1HateEvaluationTransfersToSameAffect h k e related (IV45 H h k human base) aim

theorem IV45c2 (H : Hostility V) (h k e : M.Thing)
    (order : H.inCivicOrder h) (fromHate : H.followsFromHate h k e)
    (aim : H.aimsHarm h k e) : H.dishonorable h e ∧ H.unjustInOrder h e :=
  H.b45c2CivilCriteriaApplyToSameAim h k e order fromHate aim

theorem IV46 (H : Hostility V) (h k e : M.Thing) (human : N.human k)
    (related : H.relatedAffect h k e) (prior retaliation kindness relief : Nat)
    (rational : H.rationallyActs h) (available : H.generosityAvailable h k)
    (fresh : 0 < retaliation) (sufficient : prior < kindness) (newJoy : 0 < relief) :
    H.strivesForGenerosity h k ∧ prior < prior + retaliation ∧
      retainedHate prior kindness = 0 ∧ kindness < transformedLove kindness relief :=
  ⟨H.b46ChoosesFeasibleNonRetaliation h k e rational available related (IV45c1 H h k e human related),(III43 prior retaliation kindness fresh sufficient).1,
    (III44 prior kindness relief sufficient newJoy)⟩

/-- Same uncertain circumstance, but potentially distinct episode tokens.
    A hope/fear pair is not equated to sadness in all of its components. -/
structure UncertaintyEvaluation (U : BodilyUtility V) where
  hopes : M.Thing → M.Thing → Prop
  fears : M.Thing → M.Thing → Prop
  sameUncertainContext : M.Thing → M.Thing → M.Thing → Prop
  pureGood : M.Thing → M.Thing → Prop
  constrainedBySadness : M.Thing → M.Thing → M.Thing → Prop
  b47HopeIncludesFearOfSameUncertainty :
    ∀ h x, hopes h x → ∃ y, fears h y ∧ sameUncertainContext h x y
  b47FearReducesRange : ∀ h b y baseline, fears h y →
    U.bodilyRange b y < U.bodilyRange b baseline
  b47FearIsSadAspectOfHope : ∀ h x y, hopes h x → fears h y →
    sameUncertainContext h x y → constrainedBySadness h x y
  b47FearIsOwnSadAspect : ∀ h y, fears h y → constrainedBySadness h y y
  b47PureGoodCannotIncludeDirectHarm :
    ∀ h x y, constrainedBySadness h x y → U.harmsInCapacity h y → ¬ pureGood h x

theorem IV47 {U : BodilyUtility V} (Q : UncertaintyEvaluation U)
    (h b x base : M.Thing) :
    (Q.hopes h x → ¬ Q.pureGood h x) ∧ (Q.fears h x → ¬ Q.pureGood h x) := by
  have fearHarm (y : M.Thing) (fear : Q.fears h y) :=
    IV41Sorrow U h b y base (Q.b47FearReducesRange h b y base fear)
  exact ⟨fun hope =>
    let ⟨y,fear,same⟩ := Q.b47HopeIncludesFearOfSameUncertainty h x hope
    Q.b47PureGoodCannotIncludeDirectHarm h x y (Q.b47FearIsSadAspectOfHope h x y hope fear same) (fearHarm y fear),
    fun fear =>
      Q.b47PureGoodCannotIncludeDirectHarm h x x (Q.b47FearIsOwnSadAspect h x fear) (fearHarm x fear)⟩

end EthicaPartIV
#print axioms EthicaPartIV.IV45
#print axioms EthicaPartIV.IV45c1
#print axioms EthicaPartIV.IV45c2
#print axioms EthicaPartIV.IV46
#print axioms EthicaPartIV.IV47
