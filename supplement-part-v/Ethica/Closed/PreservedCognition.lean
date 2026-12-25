import Ethica.Closed.IntellectualLoveAspects
import Ethica.Closed.RationalCertainty

namespace EthicaClosed.ThroughVEternalKnowledge
open EthicaPartII EthicaPartV
variable (F : EthicaClosed.ThroughVEternalKnowledge)

/-- Reason's necessary contemplation is not itself an act of intuitive
love. Its atemporal reading and preservation require their own laws. -/
structure RationalPreservationLaws
    {J : DivineFeatureContext F} {R : IntuitiveCausalLaws F J}
    (L : IntuitiveJoyLaws F J R) (O : IrremovabilityReading F L) where
  truth : TruthBridges F.N
  errorVocabulary : ErrorVocabulary F.N truth
  errorLaws : ErrorBridges F.N errorVocabulary
  routes : KnowledgeRoutes F.N
  kindLaws : KnowledgeKindBridges F.N routes truth errorVocabulary
  necessity : NecessityViewBridges F.N routes
  sameNecessaryContentUnderEternity :
    ∀ h x i, F.M.ideatum i = .existence x → IsKind F.N routes h i .second →
      necessity.perceivesAsNecessary h i → F.G.understandsThingUnderEternity h x i
  atemporalContentNotRemoved :
    ∀ h x i, F.G.understandsThingUnderEternity h x i → F.G.throughBodilyEssence h x i →
      (¬ F.G.throughBodilyDuration h x i) → ∀ y, ¬ O.removes y i

def StrictInclusion {α : Type _} (small large : α → Prop) : Prop :=
  (∀ x, small x → large x) ∧ ∃ x, large x ∧ ¬ small x

def AllContentsProtected {J : DivineFeatureContext F} {R : IntuitiveCausalLaws F J}
    {L : IntuitiveJoyLaws F J R} (O : IrremovabilityReading F L)
    (contents : F.M.Thing → Prop) (index : F.M.Thing → F.M.Idea) : Prop :=
  ∀ x, contents x → ∀ y, ¬ O.removes y (index x)

/-- No numeric amount is assumed. Strict inclusion compares only
retained contents; the implication to reduced passivity is a law
about the given comparison, not about arbitrary other causes. -/
structure RetainedContentComparison {J : DivineFeatureContext F} {R : IntuitiveCausalLaws F J}
    {L : IntuitiveJoyLaws F J R} (O : IrremovabilityReading F L) where
  retainedAt : F.M.Thing → F.M.Time → F.M.Thing → Prop
  moreBadPassivity : F.M.Thing → F.M.Time → F.M.Time → Prop
  moreFearOfDeath : F.M.Thing → F.M.Time → F.M.Time → Prop
  protectedGrowthReducesBadPassivity :
    ∀ h s t index, StrictInclusion (retainedAt h s) (retainedAt h t) →
      AllContentsProtected F O (retainedAt h t) index → moreBadPassivity h s t
  diminishedPassivityReducesFear :
    ∀ h s t, moreBadPassivity h s t → moreFearOfDeath h s t

/-- A reasoned idea has its own non-removal route via II.44 and V.29,
    rather than being called an instance of intuitive love. -/
theorem V38ReasonedContentProtection {J : DivineFeatureContext F} {R : IntuitiveCausalLaws F J}
    {L : IntuitiveJoyLaws F J R} {O : IrremovabilityReading F L}
    (B : RationalPreservationLaws F L O) (h x : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (xActual : F.M.Exists x)
    (weMeanX : F.M.ideatum i = .existence x) (reason : IsKind F.N B.routes h i .second) :
    ∀ y, ¬ O.removes y i := by
  have grasp := (F.E.constitutionLayer.II44 B.truth B.errorVocabulary B.errorLaws
    B.routes B.kindLaws B.necessity h x i human actual xActual weMeanX reason).2.2
  have eternal := B.sameNecessaryContentUnderEternity h x i weMeanX reason grasp
  obtain ⟨notDuration,essence⟩ := F.V29 h x i human actual eternal
  exact B.atemporalContentNotRemoved h x i eternal essence notDuration

/-- Same fixed subject, same idea of any given content, separate
grounds for reason and intuition. Non-removal is actually derived
on both branches rather than supplied as the theorem's premise. -/
theorem V38Protection (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (O : IrremovabilityReading F L) (B : RationalPreservationLaws F L O)
    (h b : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode) :
    ∃ g a seed, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
      ∀ (contents : F.M.Thing → Prop) (index : F.M.Thing → F.M.Idea),
        (∀ x, contents x →
          (F.M.Exists x ∧ F.M.ideatum (index x) = .existence x ∧
            IsKind F.N B.routes h (index x) .second) ∨
          (F.derivation.followsInMind [seed] (index x) h ∧ R.explainsSingularEssence (index x) x)) →
        AllContentsProtected F O contents index := by
  obtain ⟨g,a,seed,hg,adequate,ground,route⟩ :=
    F.V37 J R L S O h b self episode human actual direct selfEternal bodyEternal
  refine ⟨g,a,seed,hg,adequate,ground,?_⟩
  intro contents index classified x hx y
  rcases classified x hx with ⟨xActual,weMeanX,reason⟩ | ⟨step,target⟩
  · exact F.V38ReasonedContentProtection B h x (index x) human actual xActual weMeanX reason y
  · exact (route (index x) x step target y).2

/-- Compare retained contents of the same mind, not arbitrary sets.
The additional effect law is stated separately from what is preserved. -/
theorem V38 (J : DivineFeatureContext F) (R : IntuitiveCausalLaws F J)
    (L : IntuitiveJoyLaws F J R) (S : LoveAspectLaws F J R L)
    (O : IrremovabilityReading F L) (B : RationalPreservationLaws F L O)
    (K : RetainedContentComparison F O) (h b : F.M.Thing) (s t : F.M.Time)
    (self episode : F.M.Idea) (index : F.M.Thing → F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfEternal : F.G.understandsThingUnderEternity h h self)
    (bodyEternal : F.G.understandsThingUnderEternity h b episode)
    (compared : StrictInclusion (K.retainedAt h s) (K.retainedAt h t)) :
    ∃ g a seed, F.M.God g ∧ F.N.AdequateIdea seed ∧ R.attributeEssence g a seed ∧
      ((∀ x, K.retainedAt h t x →
          (F.M.Exists x ∧ F.M.ideatum (index x) = .existence x ∧
            IsKind F.N B.routes h (index x) .second) ∨
          (F.derivation.followsInMind [seed] (index x) h ∧ R.explainsSingularEssence (index x) x)) →
        AllContentsProtected F O (K.retainedAt h t) index ∧
          K.moreBadPassivity h s t ∧ K.moreFearOfDeath h s t) := by
  obtain ⟨g,a,seed,hg,adequate,ground,preserves⟩ :=
    F.V38Protection J R L S O B h b self episode human actual direct selfEternal bodyEternal
  refine ⟨g,a,seed,hg,adequate,ground,?_⟩
  intro classified
  have immune := preserves _ index classified
  have less := K.protectedGrowthReducesBadPassivity h s t index compared immune
  exact ⟨immune,less,K.diminishedPassivityReducesFear h s t less⟩

/-- A counterexample to the bare inference from retained contents to
reduced distress: containment constrains neither comparison function. -/
theorem preservedContentAloneDoesNotComparePassivity :
    ∃ first second : Bool → Prop, ∃ badness : Bool → Nat,
      StrictInclusion first second ∧ ¬ badness true < badness false :=
  ⟨(· = false), (fun _ => True), (fun b => if b then 2 else 1),
    ⟨fun _ _ => trivial, ⟨true,trivial,by decide⟩⟩, by decide⟩

end EthicaClosed.ThroughVEternalKnowledge

#print axioms EthicaClosed.ThroughVEternalKnowledge.V38Protection
#print axioms EthicaClosed.ThroughVEternalKnowledge.preservedContentAloneDoesNotComparePassivity
#print axioms EthicaClosed.ThroughVEternalKnowledge.V38
