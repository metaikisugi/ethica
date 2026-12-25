import Ethica.Closed.TruthAndError
import Ethica.PartII.II38ToII40

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : EthicaClosed.ThroughIIConstitution)
variable (A : AffectionLayer F)

structure CommonKnowledgeLayer where
  common : CommonalityVocabulary F.N
  recognition : CommonNotionBridges F.N common A.content
  asCommon : F.M.Thing → F.M.Thing → F.M.Idea → Prop
  sharedFeatureConceptionRetainsItsMarks :
    ∀ h a k q mark, asCommon h a q → F.N.perceivesOccurrenceIdea h q →
      recognition.isIdeaOfFeature k a → F.N.perceivesOccurrenceIdea h k →
      F.N.genuineIntrinsicIdeaMark mark → F.N.hasIntrinsicIdeaMark k mark →
      F.N.hasIntrinsicIdeaMark q mark

variable (K : CommonKnowledgeLayer F A)

/-- One part-whole feature can be common while no single individual's
essence is its necessary condition. Modal separability is not
inferred from similarity of observed bodies. -/
theorem II37 (family : F.M.Thing → Prop) (a : F.M.Thing)
    (common : CommonInFamily F.N K.common family a)
    (separable : ∀ x, family x → ConceptCanBeSeparatedInsideFamily F.N family x) :
    ∀ x, family x → ¬ F.N.EssentialByDoubleDependence a x := by
  intro x relevant
  obtain ⟨w,y,admissible,other,_,there,notX⟩ := separable x relevant
  have feature := K.common.featureConceivedWhenBearerIs a y w (common.1 y other) admissible there
  exact fun ess => notX ((ess w admissible).2.mpr feature)

/-- Projection of the common feature of an already selected,
perceived bodily change. This lemma needs no complete common-notion
package and can be used in the later divine-essence proof. -/
theorem commonFeatureAtPercept (W : BodyMotion F.N) (L : InteractionLaws W)
    (C : AffectionContent W) (S : CommonalityVocabulary F.N)
    (K : CommonNotionBridges F.N S C) (family : F.M.Thing → Prop)
    (a h b e : F.M.Thing) (o : F.M.Operation) (i : F.M.Idea)
    (common : CommonInFamily F.N S family a) (fb : family b) (fe : family e)
    (joint : W.jointlyDeterminesEffect b e o) (via : K.actsThroughFeature b e o a)
    (rep : F.N.occurrenceRepresentedBy i b o) (seen : F.N.perceivesOccurrenceIdea h i) :
    ∃ k, K.isIdeaOfFeature k a ∧ F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k := by
  obtain ⟨inner,outer⟩ := Extended.II16 F.toThroughII.I F.toThroughII.II W L C b e o i joint rep
  have marks := K.b38InvariantFeatureCarriedInThisAffection family a b e o i common
    fb fe via rep inner outer
  obtain ⟨k,feature,access,returns⟩ := K.b38ProjectionOfFeaturePreservesAccessAndMarks h i a seen marks
  exact ⟨k,feature,access,fun mark real => returns mark real (marks mark real)⟩

/-- Carry the one invariant feature through the actual percept;
this does not transfer the whole percept's causal insufficiency
onto the feature, or make the whole percept adequate. -/
theorem commonNotionAtAffection (family : F.M.Thing → Prop) (a h g b e : F.M.Thing) (o : F.M.Operation)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (external : F.N.Body e)
    (common : CommonInFamily F.N K.common family a) (fb : family b) (fe : family e)
    (joint : A.motion.jointlyDeterminesEffect b e o)
    (relevant : K.recognition.actsThroughFeature b e o a) :
    ∃ i k, F.N.occurrenceRepresentedBy i b o ∧ F.N.perceivesOccurrenceIdea h i ∧
      K.recognition.isIdeaOfFeature k a ∧ F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k := by
  obtain ⟨i,rep,_,_,seen,_,_⟩ :=
    F.II16Perceived A h g b e human actual hg own external o joint
  obtain ⟨k,feature,access,adequate⟩ := F.commonFeatureAtPercept A.motion A.interaction A.content
    K.common K.recognition family a h b e o i common fb fe joint relevant rep seen
  exact ⟨i,k,rep,seen,feature,access,adequate⟩

/-- Arbitrary common feature, not just the feature supplied by
common extension. The particular human's access to an affection
through that feature is required independently. -/
theorem II38ForAnyCommonFeature (a h g : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (common : CommonInFamily F.N K.common F.N.Body a)
    (access : ∀ b, F.N.Body b → F.N.directMindObject h b →
      ∃ e o, F.N.Body e ∧ A.motion.jointlyDeterminesEffect b e o ∧
        K.recognition.actsThroughFeature b e o a) :
    ∀ q, K.asCommon h a q → F.N.perceivesOccurrenceIdea h q → F.N.AdequateIdea q := by
  obtain ⟨b,_,body,_,_,_,own,_,_⟩ := F.II13 h g human actual hg
  obtain ⟨e,o,external,joint,via⟩ := access b body own
  obtain ⟨i,k,_,_,feature,seen,adequate⟩ := F.commonNotionAtAffection A K F.N.Body
    a h g b e o human actual hg own external common body external joint via
  exact fun q commonQ seenQ mark real =>
    K.sharedFeatureConceptionRetainsItsMarks h a k q mark commonQ seenQ feature seen real (adequate mark real)

/-- A universal feature, under the designated realization of that
feature as common. Transfer of all intrinsic marks is stated
explicitly; the idea tokens need not be numerically identical. -/
theorem II38 (L : InitialPhysicsLaws A.motion) (M₀ : BodyMotionBridges A.motion)
    (g : F.M.Thing) (hg : F.M.God g) :
    ∃ a, CommonInFamily F.N K.common F.N.Body a ∧
      ∀ h, F.N.human h → F.M.Exists h →
      (∃ k, K.recognition.isIdeaOfFeature k a ∧ F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k) ∧
      (∀ q, K.asCommon h a q → F.N.perceivesOccurrenceIdea h q → F.N.AdequateIdea q) := by
  obtain ⟨a,_,extended,all⟩ :=
    Extended.bodyLemma2 F.toThroughII.I F.toThroughII.II A.motion L M₀ g hg
  have common := K.recognition.b38cSharedExtensionGivesPartWholeFeature a extended (fun x hx => (all x hx).1)
  refine ⟨K.recognition.extensionFeature a,common,?_⟩
  intro h human actual
  obtain ⟨b,_,body,_,_,_,own,_,_⟩ := F.II13 h g human actual hg
  obtain ⟨e,o,be,joint,_,feature⟩ := K.recognition.b38cAccessToAnAffectionThroughThisExtension
    h b a human own body extended (all b body).1
  obtain ⟨i,k,_,_,recognized,seen,adequate⟩ := F.commonNotionAtAffection A K F.N.Body _ h g b e o
    human actual hg own be common body be joint feature
  exact ⟨⟨k,recognized,seen,adequate⟩,fun q asK present mark real =>
    K.sharedFeatureConceptionRetainsItsMarks h _ k q mark asK present recognized seen real (adequate mark real)⟩

theorem II38c (L : InitialPhysicsLaws A.motion) (M₀ : BodyMotionBridges A.motion)
    (g : F.M.Thing) (hg : F.M.God g) :
    ∃ a, ∀ h, F.N.human h → F.M.Exists h →
      ∃ i, K.recognition.isIdeaOfFeature i a ∧ F.N.perceivesOccurrenceIdea h i ∧ F.N.AdequateIdea i := by
  obtain ⟨a,_,existsNotion⟩ := F.II38 A K L M₀ g hg
  exact ⟨a,fun h human actual => (existsNotion h human actual).1⟩

theorem II39 (family : F.M.Thing → Prop) (a h g b e : F.M.Thing) (o : F.M.Operation)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (external : F.N.Body e)
    (common : CommonInFamily F.N K.common family a) (fb : family b) (fe : family e)
    (joint : A.motion.jointlyDeterminesEffect b e o)
    (relevant : K.recognition.actsThroughFeature b e o a) :
    ∃ i k, F.N.occurrenceRepresentedBy i b o ∧ F.N.perceivesOccurrenceIdea h i ∧
      K.recognition.isIdeaOfFeature k a ∧ F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k :=
  F.commonNotionAtAffection A K family a h g b e o human actual hg own external common fb fe joint relevant

/-- Distinct features count as distinct adequate ideas only with
the declared identification rule for content. No comparison of
psychological aptitude is inferred from mere cardinality. -/
theorem II39c (family : F.M.Thing → Prop) (h g b : F.M.Thing) (n : Nat)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (fb : family b)
    (features : AtLeast F.M.Thing n (fun a =>
      CommonInFamily F.N K.common family a ∧
        ∃ e o, F.N.Body e ∧ family e ∧ A.motion.jointlyDeterminesEffect b e o ∧
          K.recognition.actsThroughFeature b e o a))
    (distinguishes : ∀ i a c, K.recognition.isIdeaOfFeature i a → K.recognition.isIdeaOfFeature i c → a = c) :
    AtLeast F.M.Idea n (fun i => F.N.perceivesOccurrenceIdea h i ∧ F.N.AdequateIdea i) := by
  apply II39cFeatureCardinality F.N K.recognition.isIdeaOfFeature (F.N.perceivesOccurrenceIdea h) _ n
    features _ distinguishes
  rintro a ⟨common,e,o,body,fe,joint,feature⟩
  obtain ⟨i,k,_,_,qualified,seen,adequate⟩ := F.II39 A K family a h g b e o
    human actual hg own body common fb fe joint feature
  exact ⟨k,qualified,seen,adequate⟩

/-- On one and the same original percept an adequate common
feature is projected, even though the independent external body
is not fully explained by that original percept. -/
theorem II39WithIncompleteExternalExplanation (E : ExplanationScope F.N)
    (X : ExternalScopeBridges A.content E) (family : F.M.Thing → Prop)
    (a h g b e : F.M.Thing) (o : F.M.Operation)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (external : F.N.Body e)
    (common : CommonInFamily F.N K.common family a) (fb : family b) (fe : family e)
    (joint : A.motion.jointlyDeterminesEffect b e o)
    (relevant : K.recognition.actsThroughFeature b e o a) :
    ∃ i k, F.N.occurrenceRepresentedBy i b o ∧ F.N.perceivesOccurrenceIdea h i ∧
      ¬ AdequatelyExplains E i e ∧ K.recognition.isIdeaOfFeature k a ∧
      F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k := by
  obtain ⟨i,k,rep,seen,recognized,seenK,adequateK⟩ :=
    F.II39 A K family a h g b e o human actual hg own external common fb fe joint relevant
  exact ⟨i,k,rep,seen,(F.II25ForAnyPercept A E X b e o i joint rep).2.2,recognized,seenK,adequateK⟩

/-- Adequacy is carried by the marks of the actual derivation's
premises; the seeing of the conclusion and its marks use different
laws. This is the original all-premises-adequate route. -/
theorem II40 (D : DerivationBridges F.N) (h : F.M.Thing) (ps : List F.M.Idea) (q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (derives : D.followsInMind ps q h)
    (premises : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p) :
    F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q := by
  have scope := (Extended.II11c F.toThroughII.I F.toThroughII.II
    F.humanOrigin F.constitution F.partInIntellect h human actual).2
  have localRoute := D.b40ScopedDerivation h ps q derives (fun p hp => (scope p).mpr (premises p hp).1)
  exact ⟨(scope q).mp (D.b40ConclusionRemainsInMind h ps q localRoute),
    fun mark real => D.b40IntrinsicMarksPreserved h ps q localRoute mark real
      (fun p hp => (premises p hp).2 mark real)⟩

/-- Different premises may supply different indispensable marks.
This is a separate strengthened transfer law, not claimed by II.40
or obtained just by taking a union of beliefs. -/
structure JointMarkTransfer (D : DerivationBridges F.N) : Prop where
  derivationRetainsSupportedMark :
    ∀ h ps q mark, D.followsQuaMind ps q h → F.N.genuineIntrinsicIdeaMark mark →
      (∃ p ∈ ps, F.N.hasIntrinsicIdeaMark p mark) → F.N.hasIntrinsicIdeaMark q mark

theorem II40FromJointMarks (D : DerivationBridges F.N) (J : JointMarkTransfer F D)
    (h : F.M.Thing) (ps : List F.M.Idea) (q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (derives : D.followsInMind ps q h)
    (seen : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p)
    (coverage : ∀ mark, F.N.genuineIntrinsicIdeaMark mark → ∃ p ∈ ps, F.N.hasIntrinsicIdeaMark p mark) :
    F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q := by
  have scope := (Extended.II11c F.toThroughII.I F.toThroughII.II
    F.humanOrigin F.constitution F.partInIntellect h human actual).2
  have localRoute := D.b40ScopedDerivation h ps q derives (fun p hp => (scope p).mpr (seen p hp))
  exact ⟨(scope q).mp (D.b40ConclusionRemainsInMind h ps q localRoute),
    fun mark real => J.derivationRetainsSupportedMark h ps q mark localRoute real (coverage mark real)⟩

theorem II40True (D : DerivationBridges F.N) (R : TruthBridges F.N)
    (h : F.M.Thing) (ps : List F.M.Idea) (q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (derives : D.followsInMind ps q h)
    (premises : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p)
    (adequateHere : R.adequacyInMind q h) : F.M.isTrueIdea q := by
  obtain ⟨seen,adequate⟩ := F.II40 D h ps q human actual derives premises
  exact F.II34 R h q human actual seen adequate adequateHere

/-- Local witness that the joint-mark antecedent does not reduce
to any of the individual premise ideas being complete. -/
theorem sharedMarksMayBeJointlyCompleteWithoutACompletePremise :
    ∃ has : Bool → Bool → Prop, (∀ mark, ∃ p, has p mark) ∧
      (∀ p, ∃ mark, ¬ has p mark) := by
  refine ⟨fun p mark => p = mark,fun mark => ⟨mark,rfl⟩,?_⟩
  intro p
  cases p
  · exact ⟨true,Bool.noConfusion⟩
  · exact ⟨false,Bool.noConfusion⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.II37
#print axioms EthicaClosed.ThroughIIConstitution.II38
#print axioms EthicaClosed.ThroughIIConstitution.II38c
#print axioms EthicaClosed.ThroughIIConstitution.II39
#print axioms EthicaClosed.ThroughIIConstitution.II40
#print axioms EthicaClosed.ThroughIIConstitution.II40FromJointMarks
#print axioms EthicaClosed.ThroughIIConstitution.II40True
#print axioms EthicaClosed.ThroughIIConstitution.II39c
#print axioms EthicaClosed.ThroughIIConstitution.II39WithIncompleteExternalExplanation
#print axioms EthicaClosed.ThroughIIConstitution.II38ForAnyCommonFeature
#print axioms EthicaClosed.ThroughIIConstitution.sharedMarksMayBeJointlyCompleteWithoutACompletePremise
