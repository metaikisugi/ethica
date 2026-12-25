import Ethica.Closed.BodilyPrincipalLove
import Ethica.PartV.Freedom
import Ethica.Closed.PracticalAgency
import Ethica.Closed.AffectOrderAndDetachment
import Ethica.Closed.PreservedCognition

namespace EthicaClosed.ThroughVEternalKnowledge
open EthicaPartV
variable (F : EthicaClosed.ThroughVEternalKnowledge)

/-- V.42 on the same intuitive derivation used in V.32c. Capacity
to restrain is not complete control or total absence of passion.
Absence of a prior reward condition does not deny that restraint
can have other causes. -/
theorem V42 (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : Freedom L.love)
    (h b : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    ∃ g a seed, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
      ∀ q x, F.derivation.followsInMind [seed] q h → R.explainsSingularEssence q x →
        S.blessed h g q ∧ S.virtueInAct h q ∧ S.capacityToRestrain h q ∧
          ¬ S.receivedBecauseOfPriorRestraint h q := by
  obtain ⟨g,a,seed,hg,clear,root,route⟩ :=
    F.V32c J R L h b self episode human actual direct selfEternal bodyEternal
  refine ⟨g,a,seed,hg,clear,root,?_⟩
  intro q x path essence
  have love := (route q x path essence).2
  have act := S.b42IntuitiveLoveIsActive h g q love
  exact ⟨(S.b42BlessednessIsThisIntellectualLove h g q).2 love,
    S.b42AdequateActivityIsVirtue h q act,
    S.b42AdequateActivityEnablesRestraint h q act,
    S.b42ActiveFulfillmentNotReceivedAsReward h q act love.1⟩

/-- The same intuitive idea gives an identifiable realized act. The
relation between an actual operative effect and the episode of joy
is not defined by the result that the episode is virtuous. -/
structure IntuitiveActRealization
    (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J) (L : IntuitiveJoyLaws F J R) where
  agency : ScopedAgencyLaws F.E.toThroughIVVirtue.core.affect
  realizesThisLove : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Thing → Prop
  locatesRealizedAct :
    ∀ h g q, IntellectuallyLoves L.love h g q → F.N.AdequateIdea q →
      F.N.perceivesOccurrenceIdea h q ∧ ∃ e, realizesThisLove h g q e ∧
        agency.causedThroughIdea h q e

/-- Realization and virtue of this very act of intellectual love are
    established before invoking the separate capacity-to-restrain law. -/
theorem V42RealizedVirtuousAct (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (A : IntuitiveActRealization F J R L)
    (h g : F.M.Thing) (q : F.M.Idea) (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (love : IntellectuallyLoves L.love h g q) (adequate : F.N.AdequateIdea q) :
    ∃ e, A.realizesThisLove h g q e ∧ F.E.toThroughIVVirtue.core.affect.Acts h e ∧
      F.E.toThroughIVVirtue.evaluation.VirtuousPower h e ∧
      F.E.toThroughIVVirtue.practical.reasonDirects h e := by
  let praxis : ThroughIVAgency :=
    ⟨F.E.toThroughIVVirtue,A.agency,F.E.humanOrigin,F.E.mindOrigin,F.E.mindPart⟩
  obtain ⟨seen,e,same,source⟩ := A.locatesRealizedAct h g q love adequate
  have act := ((praxis.asAgency.III01 h q human finite.1 seen).2 e source).1 adequate
  have virtue := (praxis.IV23 h e q human finite.1 seen source).2 adequate
  have reason := ((F.E.toThroughIVVirtue.IV24 h e finite human).mp virtue).1
  exact ⟨e,same,act,virtue,reason⟩

/-- Apply V.42 to an already identified, adequate intellectual love.
No new choice of a divine seed is involved. -/
theorem V42AtIdentifiedLove (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : Freedom L.love) (A : IntuitiveActRealization F J R L)
    (h g : F.M.Thing) (q : F.M.Idea) (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (love : IntellectuallyLoves L.love h g q) (adequate : F.N.AdequateIdea q) :
    S.blessed h g q ∧ (∃ e, A.realizesThisLove h g q e ∧
          F.E.toThroughIVVirtue.core.affect.Acts h e ∧
          F.E.toThroughIVVirtue.evaluation.VirtuousPower h e ∧
          F.E.toThroughIVVirtue.practical.reasonDirects h e) ∧ S.capacityToRestrain h q ∧
          ¬ S.receivedBecauseOfPriorRestraint h q := by
  have realized := F.V42RealizedVirtuousAct J R L A h g q human finite love adequate
  -- Reuse the same love and the restraint bridge of V.42. The
  -- existence/virtue of the concrete act supplies no second
  -- unconditional inference from realized acts to restraint.
  have activeLove := S.b42IntuitiveLoveIsActive h g q love
  exact ⟨(S.b42BlessednessIsThisIntellectualLove h g q).mpr love,
    realized, S.b42AdequateActivityEnablesRestraint h q activeLove,
    S.b42ActiveFulfillmentNotReceivedAsReward h q activeLove love.1⟩

theorem V42WithVirtuousEffect (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : Freedom L.love) (A : IntuitiveActRealization F J R L)
    (h b : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    ∃ g a seed, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
      ∀ q x, F.derivation.followsInMind [seed] q h → R.explainsSingularEssence q x →
        S.blessed h g q ∧ (∃ e, A.realizesThisLove h g q e ∧
          F.E.toThroughIVVirtue.core.affect.Acts h e ∧
          F.E.toThroughIVVirtue.evaluation.VirtuousPower h e ∧
          F.E.toThroughIVVirtue.practical.reasonDirects h e) ∧ S.capacityToRestrain h q ∧
          ¬ S.receivedBecauseOfPriorRestraint h q := by
  obtain ⟨g,a,seed,hg,_,clear,root,known,route⟩ :=
    F.V31 J R h b self episode human finite.1 direct selfEternal bodyEternal
  refine ⟨g,a,seed,hg,clear,root,?_⟩
  intro q x path essence
  obtain ⟨adequate,formal⟩ := route q x path essence
  obtain ⟨_,fulfils,cause⟩ := F.V32JoyAt J R L h g x episode seed q a root path essence adequate formal known
  have love := F.V32cLoveFromJoy J R L h g q fulfils cause
  exact F.V42AtIdentifiedLove J R L S A h g q human finite love adequate

/-- V.39 and V.42 share the very same qualified idea, via a single
attribute seed. The principal episode itself need not equal the effect. -/
theorem V39AndV42OnSameIntellectualLove (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (K : PrincipalLoveGrounds F J R L) (V : Freedom L.love) (A : IntuitiveActRealization F J R L)
    (h b x y : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (direct : F.N.directMindObject h b)
    (greater : K.utility.bodilyRange b x < K.utility.bodilyRange b y)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    K.preparation.principalPartEternal h ∧
      ∃ g a seed e q target, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
        K.preparation.principalLoveEpisode h g e ∧ K.preparation.intellectualAspectOf e q ∧
        F.derivation.followsInMind [seed] q h ∧ R.explainsSingularEssence q target ∧
        F.N.AdequateIdea q ∧ IntellectuallyLoves L.love h g q ∧ L.love.eternalLoveAspect q ∧
        V.blessed h g q ∧ (∃ e, A.realizesThisLove h g q e ∧
          F.E.toThroughIVVirtue.core.affect.Acts h e ∧
          F.E.toThroughIVVirtue.evaluation.VirtuousPower h e ∧
          F.E.toThroughIVVirtue.practical.reasonDirects h e) ∧ V.capacityToRestrain h q ∧
          ¬ V.receivedBecauseOfPriorRestraint h q := by
  obtain ⟨eternalPart,g,a,seed,e,q,target,hg,clear,root,principal,aspect,path,essence,adequate,love,eternal⟩ :=
    F.V39WithIntuitiveWitness J R L S K h b x y self episode human finite.1 direct greater
      selfEternal bodyEternal
  exact ⟨eternalPart,g,a,seed,e,q,target,hg,clear,root,principal,aspect,path,essence,adequate,love,eternal,
    F.V42AtIdentifiedLove J R L V A h g q human finite love adequate⟩

/-- Compare experiential stages of the same mind without giving an
atemporal idea a changing truth-value. The additional bridge is from
greater joy in an intellectual love to knowledge of a specified affect,
not to an enlarged or already protected collection of ideas. -/
def realizationAgency (G : ScopedAgencyLaws F.E.toThroughIVVirtue.core.affect) : ThroughIIIAgency :=
  ⟨F.E.toThroughIVVirtue.core,G,F.E.humanOrigin,F.E.mindOrigin,F.E.mindPart⟩

structure ComparativeIntuitiveJoy
    (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J) (L : IntuitiveJoyLaws F J R)
    (G : ScopedAgencyLaws F.E.toThroughIVVirtue.core.affect)
    (D : ThroughIIIAgency.ComparativeAffectUnderstanding (F.realizationAgency G)) where
  moreJoyInSameLove : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Time → F.M.Time → Prop
  joyTracksKnowledgeOfThisAspect :
    ∀ h g q e s t, IntellectuallyLoves L.love h g q → moreJoyInSameLove h g q s t →
      D.comparesAtSameAspect h e s t → D.moreKnown h e s t

/-- V.42's comparative claims share the subject and stages, but the
local regulation of an affect and less harmful passivity overall are
different conclusions, with genuinely different hypotheses. -/
theorem V42CompareSameStages (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (O : IrremovabilityReading F L) (B : RationalPreservationLaws F L O)
    (K : RetainedContentComparison F O)
    (G : ScopedAgencyLaws F.E.toThroughIVVirtue.core.affect)
    (D : ThroughIIIAgency.ComparativeAffectUnderstanding (F.realizationAgency G))
    (C : ComparativeIntuitiveJoy F J R L G D)
    (h b e : F.M.Thing) (s t : F.M.Time) (self episode : F.M.Idea)
    (index : F.M.Thing → F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode)
    (compared : StrictInclusion (K.retainedAt h s) (K.retainedAt h t))
    (same : D.comparesAtSameAspect h e s t) :
    ∃ g a seed, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
      ((∀ x, K.retainedAt h t x →
          (F.M.Exists x ∧ F.M.ideatum (index x) = .existence x ∧
            EthicaPartII.IsKind F.N B.routes h (index x) .second) ∨
          (F.derivation.followsInMind [seed] (index x) h ∧ R.explainsSingularEssence (index x) x)) →
        ∀ q, IntellectuallyLoves L.love h g q → C.moreJoyInSameLove h g q s t →
          D.moreGoverned h e s t ∧ D.lessPassive h e s t ∧ K.moreBadPassivity h s t) := by
  obtain ⟨g,a,seed,hg,clear,root,globalLess⟩ :=
    F.V38 J R L S O B K h b s t self episode index human actual direct selfEternal bodyEternal compared
  refine ⟨g,a,seed,hg,clear,root,?_⟩
  intro classified q love joy
  have know := C.joyTracksKnowledgeOfThisAspect h g q e s t love joy same
  obtain ⟨control,localLess⟩ := (F.realizationAgency G).V03c D h e s t same know
  exact ⟨control,localLess,(globalLess classified).2.1⟩

end EthicaClosed.ThroughVEternalKnowledge
#print axioms EthicaClosed.ThroughVEternalKnowledge.V42

#print axioms EthicaClosed.ThroughVEternalKnowledge.V42WithVirtuousEffect

#print axioms EthicaClosed.ThroughVEternalKnowledge.V42CompareSameStages

#print axioms EthicaClosed.ThroughVEternalKnowledge.V39AndV42OnSameIntellectualLove
