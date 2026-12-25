import Ethica.Closed.IntuitiveDerivation

namespace EthicaClosed.ThroughVEternalKnowledge
open EthicaPartII EthicaPartV
variable (F : EthicaClosed.ThroughVEternalKnowledge)

/-- Distinguish an atemporal basis, an atemporal affection as
explained by that basis, and the finite representation of the
same self-directed act. None is numerical identity of idea tokens. -/
structure LoveAspectLaws (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) where
  derivationHasEternalGround :
    ∀ h g a seed q x, F.M.God g → R.attributeEssence g a seed →
      F.N.AdequateIdea seed → F.derivation.followsInMind [seed] q h →
      R.explainsSingularEssence q x → L.love.hasEternalGround q
  loveInheritsEternalGround :
    ∀ h g q, L.love.hasEternalGround q → IntellectuallyLoves L.love h g q → L.love.eternalLoveAspect q
  unlimitedPerfection : ∀ g, F.M.God g → L.love.infinitePerfection g
  divineSelfConception :
    ∀ g i, F.M.God g → F.N.comprehensiveIdeaOf i g →
      F.M.ExistsNecessarily (F.N.ideaMode i) → F.M.InGod g (F.N.ideaMode i) →
      F.M.essenceInvolvesExistence g → L.love.contemplatesSelf g i ∧ L.love.seesCauseAsEternal g g i
  fulfilmentOfDivineSelfConception :
    ∀ g i, L.love.infinitePerfection g → L.love.contemplatesSelf g i →
      L.love.fulfillmentByUnderstanding g i ∧ L.love.intellectualInfinity i
  restrictedSelfConception :
    ∀ h g i j, F.M.God g → h ≠ g → F.M.InGod g h → F.M.ConceivedThroughGod g h →
      L.love.contemplatesSelf h i → L.love.seesCauseAsEternal h g i →
      L.love.contemplatesSelf g j → L.love.intellectualInfinity j →
      L.love.representsRestrictedActivity h g i j

/-- Eternity of the intellectual love is not the date of an episode.
    The two transfers (derivation to ground, and ground to the love)
    are used explicitly for the same conclusion. -/
theorem V33EternalAspectFromActualRoute (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (h g x : F.M.Thing) (a : F.M.Attribute) (seed q : F.M.Idea)
    (hg : F.M.God g) (root : R.attributeEssence g a seed) (clear : F.N.AdequateIdea seed)
    (path : F.derivation.followsInMind [seed] q h) (target : R.explainsSingularEssence q x)
    (loves : IntellectuallyLoves L.love h g q) :
    L.love.hasEternalGround q ∧ L.love.eternalLoveAspect q := by
  have ground := S.derivationHasEternalGround h g a seed q x hg root clear path target
  exact ⟨ground,S.loveInheritsEternalGround h g q ground loves⟩

/-- V.33 uses an explicit transfer of the aspect, not only I.A3:
a necessarily resulting effect need not inherit the eternal status
of the ground solely because it is necessary. -/
theorem V33WithAdequateConclusion (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (h b : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    ∃ g a seed, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
      ∀ q x, F.derivation.followsInMind [seed] q h → R.explainsSingularEssence q x →
        F.N.AdequateIdea q ∧ L.love.contemplatesSelf h q ∧ IntellectuallyLoves L.love h g q ∧ L.love.eternalLoveAspect q := by
  obtain ⟨g,a,seed,hg,_,clear,root,known,route⟩ :=
    F.V31 J R h b self episode human actual direct selfEternal bodyEternal
  refine ⟨g,a,seed,hg,clear,root,?_⟩
  intro q x path target
  obtain ⟨adequate,caused⟩ := route q x path target
  obtain ⟨selfView,fulfilled,sees⟩ :=
    F.V32JoyAt J R L h g x episode seed q a root path target adequate caused known
  have loves := F.V32cLoveFromJoy J R L h g q fulfilled sees
  exact ⟨adequate,selfView,loves,(F.V33EternalAspectFromActualRoute J R L S
    h g x a seed q hg root clear path target loves).2⟩

theorem V33 (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (h b : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    ∃ g a seed, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
      ∀ q x, F.derivation.followsInMind [seed] q h → R.explainsSingularEssence q x →
        L.love.contemplatesSelf h q ∧ IntellectuallyLoves L.love h g q ∧ L.love.eternalLoveAspect q := by
  obtain ⟨g,a,seed,hg,clear,root,route⟩ :=
    F.V33WithAdequateConclusion J R L S h b self episode human actual direct selfEternal bodyEternal
  exact ⟨g,a,seed,hg,clear,root,fun q x path target => (route q x path target).2⟩

/-- II.3 supplies the comprehensive divine idea. The self-conception
    field gives its affective interpretation before infinity and love. -/
theorem V35DivineSelfConceptionBeforeLove (J : DivineFeatureContext F)
    (R : IntuitiveCausalLaws F J) (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (g : F.M.Thing) (hg : F.M.God g) :
    ∃ j, F.N.comprehensiveIdeaOf j g ∧ F.M.ExistsNecessarily (F.N.ideaMode j) ∧
      L.love.contemplatesSelf g j ∧ L.love.seesCauseAsEternal g g j := by
  obtain ⟨j,whole,necessary,onlyHere⟩ := F.E.rootII.II03 g hg
  obtain ⟨selfView,sees⟩ := S.divineSelfConception g j hg whole necessary
    ((onlyHere g).mpr rfl) (EthicaPartI.Extended.I07 F.E.rootII.I g hg.1)
  exact ⟨j,whole,necessary,selfView,sees⟩

/-- Divine self-knowledge uses the comprehending idea of the
corrected II.3, including the same actual locus and necessity. -/
theorem V35 (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (g : F.M.Thing) (hg : F.M.God g) :
    ∃ j, L.love.contemplatesSelf g j ∧ IntellectuallyLoves L.love g g j ∧
      L.love.intellectualInfinity j := by
  obtain ⟨j,_,_,selfView,sees⟩ := F.V35DivineSelfConceptionBeforeLove J R L S g hg
  obtain ⟨joy,infinite⟩ := S.fulfilmentOfDivineSelfConception g j (S.unlimitedPerfection g hg) selfView
  exact ⟨j,selfView,⟨joy,sees,L.notPresentImageAlone g g j sees⟩,infinite⟩

/-- The God used by the finite route is the same God as in I.15.
    This uses uniqueness of substance, not identity of finite and divine ideas. -/
theorem V36SameGodForFiniteDependence (h g : F.M.Thing)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g) :
    h ≠ g ∧ F.M.InGod g h ∧ F.M.ConceivedThroughGod g h := by
  obtain ⟨d,hd,_,scope,_⟩ := EthicaPartI.Extended.I15 F.E.rootII.I
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 F.E.rootII.I
  have ac := F.E.rootII.I.property.b13ActualCaseAdmissible
  have same : d = g :=
    (unique d (EthicaPartI.Extended.I11GivenCandidate F.E.rootII.I d hd F.M.actualCase ac) hd.1).trans
      (unique g (EthicaPartI.Extended.I11GivenCandidate F.E.rootII.I g hg F.M.actualCase ac) hg.1).symm
  have inside : F.M.InGod g h := same ▸ (scope h finite.1).1
  have through : F.M.ConceivedThroughGod g h := same ▸ (scope h finite.1).2
  have separate := F.E.toThroughIVVirtue.toThroughIIIPersistence.finiteIndividualIsNotGod h finite g hg
  exact ⟨separate,inside,through⟩

/-- The finite loves considered here are the very acts proved by
V.32c–33; V.35 supplies their divine counterpart. The part relation
is a restriction of explanation, not an equation of tokens. -/
theorem V36 (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (h b : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    ∃ g a seed j, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
      IntellectuallyLoves L.love g g j ∧ L.love.intellectualInfinity j ∧
      ∀ q x, F.derivation.followsInMind [seed] q h → R.explainsSingularEssence q x →
        IntellectuallyLoves L.love h g q ∧ L.love.eternalLoveAspect q ∧
        L.love.representsRestrictedActivity h g q j := by
  obtain ⟨g,a,seed,hg,acceptable,root,route⟩ :=
    F.V33 J R L S h b self episode human finite.1 direct selfEternal bodyEternal
  obtain ⟨j,divineView,divineLove,infinite⟩ := F.V35 J R L S g hg
  obtain ⟨separate,inside,through⟩ := F.V36SameGodForFiniteDependence h g finite hg
  exact ⟨g,a,seed,j,hg,acceptable,root,divineLove,infinite,fun q x path target => by
    obtain ⟨humanView,humanLove,eternal⟩ := route q x path target
    exact ⟨humanLove,eternal,S.restrictedSelfConception h g q j hg separate inside through
      humanView humanLove.2.1 divineView infinite⟩⟩

/-- A passion idea marks the present state of this finite body.
The timing conclusion is obtained from V.21 rather than assumed. -/
structure TemporalPassionScope where
  temporal : TemporalMind F.N
  occursAsPassion : F.M.Thing → F.M.Thing → F.M.Time → Prop
  classifiesPassion : ∀ h e t, occursAsPassion h e t →
    F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.Suffers h e
  presentImage : ∀ h e t, occursAsPassion h e t → temporal.imaginesAt h e t

theorem V34 (A : TemporalPassionScope F) (h b e : F.M.Thing) (t : F.M.Time)
    (direct : F.N.directMindObject h b)
    (passion : A.occursAsPassion h e t) :
    F.E.toThroughIVVirtue.toThroughIIIPersistence.affect.Suffers h e ∧
      A.temporal.bodyEnduresAt b t :=
  ⟨A.classifiesPassion h e t passion,
    (EthicaPartV.V21 A.temporal h b e t direct).1 (A.presentImage h e t passion)⟩

/-- The original only-while direction excludes this dated
    passion when the very same person's body does not endure. -/
theorem V34NoDatedPassionWithoutThisBody (A : TemporalPassionScope F)
    (h b e : F.M.Thing) (t : F.M.Time)
    (direct : F.N.directMindObject h b) (absent : ¬ A.temporal.bodyEnduresAt b t) :
    ¬ A.occursAsPassion h e t :=
  fun passion => absent (F.V34 A h b e t direct passion).2

structure IrremovabilityReading {J : DivineFeatureContext F} {R : IntuitiveCausalLaws F J}
    (L : IntuitiveJoyLaws F J R) where
  contrary : F.M.Thing → F.M.Idea → Prop
  removes : F.M.Thing → F.M.Idea → Prop
  wouldFalsifyGround : F.M.Thing → F.M.Idea → Prop
  truthfulUnderAspect : F.M.Idea → Prop
  eternalExpressionIsTrue :
    ∀ h g q, IntellectuallyLoves L.love h g q → L.love.eternalLoveAspect q → truthfulUnderAspect q
  oppositionWouldFalsify :
    ∀ x q, truthfulUnderAspect q → contrary x q → wouldFalsifyGround x q
  truthDoesNotTurnFalse :
    ∀ x q, truthfulUnderAspect q → ¬ wouldFalsifyGround x q
  removalOpposes : ∀ x q, removes x q → contrary x q

/-- If an opposed or removed idea would falsify an eternal ground,
    the registered truth-preservation law excludes that very change.
    No law about remembering the idea at a time is used. -/
theorem V37NoRemovalOfTrueAspect {J : DivineFeatureContext F} {R : IntuitiveCausalLaws F J}
    {L : IntuitiveJoyLaws F J R} (O : IrremovabilityReading F L)
    (q : F.M.Idea) (truth : O.truthfulUnderAspect q) :
    ∀ y, ¬ O.contrary y q ∧ ¬ O.removes y q := by
  intro y
  have noOpposition : ¬ O.contrary y q :=
    fun opp => O.truthDoesNotTurnFalse y q truth (O.oppositionWouldFalsify y q truth opp)
  exact ⟨noOpposition,fun remove => noOpposition (O.removalOpposes y q remove)⟩

/-- No destruction of the atemporal expression qua eternal truth;
does not prohibit loss of recall or ordinary temporal joy. -/
theorem V37 (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L) (O : IrremovabilityReading F L)
    (h b : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    ∃ g a seed, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
      ∀ q x, F.derivation.followsInMind [seed] q h → R.explainsSingularEssence q x →
        ∀ y, ¬ O.contrary y q ∧ ¬ O.removes y q := by
  obtain ⟨g,a,seed,hg,clear,root,route⟩ :=
    F.V33 J R L S h b self episode human actual direct selfEternal bodyEternal
  refine ⟨g,a,seed,hg,clear,root,?_⟩
  intro q x derive target
  obtain ⟨_,love,eternal⟩ := route q x derive target
  exact F.V37NoRemovalOfTrueAspect O q (O.eternalExpressionIsTrue h g q love eternal)

end EthicaClosed.ThroughVEternalKnowledge
#print axioms EthicaClosed.ThroughVEternalKnowledge.V33
#print axioms EthicaClosed.ThroughVEternalKnowledge.V35
#print axioms EthicaClosed.ThroughVEternalKnowledge.V36
#print axioms EthicaClosed.ThroughVEternalKnowledge.V34
#print axioms EthicaClosed.ThroughVEternalKnowledge.V37
