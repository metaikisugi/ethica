import Ethica.PartII.II35ToII37

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M) {V : BodyMotion N}
variable (S : CommonalityVocabulary N) (C : AffectionContent V)

structure CommonNotionBridges where
  isIdeaOfFeature : M.Idea → M.Thing → Prop
  actsThroughFeature : M.Thing → M.Thing → M.Operation → M.Thing → Prop
  preservesFeatureMark : M.Idea → M.Thing → M.Idea → Prop
  extensionFeature : M.Attribute → M.Thing
  b38InvariantFeatureCarriedInThisAffection :
    ∀ (family : M.Thing → Prop) a b e o i, CommonInFamily N S family a →
      family b → family e → actsThroughFeature b e o a →
      N.occurrenceRepresentedBy i b o →
      C.ideaInvolvesBodyNature i b → C.ideaInvolvesBodyNature i e →
      ∀ mark, N.genuineIntrinsicIdeaMark mark → preservesFeatureMark i a mark
  b38ProjectionOfFeaturePreservesAccessAndMarks :
    ∀ h i a, N.perceivesOccurrenceIdea h i →
      (∀ mark, N.genuineIntrinsicIdeaMark mark → preservesFeatureMark i a mark) →
      ∃ k, isIdeaOfFeature k a ∧ N.perceivesOccurrenceIdea h k ∧
        (∀ mark, N.genuineIntrinsicIdeaMark mark → preservesFeatureMark i a mark →
          N.hasIntrinsicIdeaMark k mark)
  b38cSharedExtensionGivesPartWholeFeature :
    ∀ a, N.extendsAttribute a → (∀ x, N.Body x → M.ofAttribute x a) →
      CommonInFamily N S N.Body (extensionFeature a)
  b38cAccessToAnAffectionThroughThisExtension :
    ∀ h b a, N.human h → N.directMindObject h b → N.Body b →
      N.extendsAttribute a → M.ofAttribute b a →
      ∃ e o, N.Body e ∧ V.jointlyDeterminesEffect b e o ∧ N.objectOccurrence b o ∧
        actsThroughFeature b e o (extensionFeature a)

namespace Extended
variable (U : EthicaPartI.ExtendedModel) (T : ExtendedModel U)

theorem II38AtAffection (W : BodyMotion T.val.val) (L : InteractionLaws W)
    (C : AffectionContent W) (S : CommonalityVocabulary T.val.val)
    (K : CommonNotionBridges T.val.val S C)
    (family : U.val.val.Thing → Prop) (a b e h : U.val.val.Thing)
    (o : U.val.val.Operation) (i : U.val.val.Idea)
    (shared : CommonInFamily T.val.val S family a) (fb : family b) (fe : family e)
    (joint : W.jointlyDeterminesEffect b e o) (relevant : K.actsThroughFeature b e o a)
    (repr : T.val.val.occurrenceRepresentedBy i b o) (seen : T.val.val.perceivesOccurrenceIdea h i) :
    ∃ k, K.isIdeaOfFeature k a ∧ T.val.val.perceivesOccurrenceIdea h k ∧
      T.val.val.AdequateIdea k := by
  obtain ⟨own,ext⟩ := II16 U T W L C b e o i joint repr
  have marks := K.b38InvariantFeatureCarriedInThisAffection family a b e o i
    shared fb fe relevant repr own ext
  obtain ⟨k,rep,access,retention⟩ := K.b38ProjectionOfFeaturePreservesAccessAndMarks h i a seen marks
  exact ⟨k,rep,access,fun mark real => retention mark real (marks mark real)⟩

/-- If both bodies belong to the local family and the actual
    interaction runs through the common property, global frequency is
    not needed. A projected notion can be adequate while the entire
    first-order affection is still confused. -/
theorem II39 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (L : InteractionLaws W)
    (C : AffectionContent W) (S : CommonalityVocabulary T.val.val)
    (K : CommonNotionBridges T.val.val S C)
    (fam : U.val.val.Thing → Prop) (a h g : U.val.val.Thing)
    (hum : T.val.val.human h) (act : U.val.val.Exists h) (hg : U.val.val.God g)
    (common : CommonInFamily T.val.val S fam a) :
    ∃ b, T.val.val.Body b ∧ T.val.val.directMindObject h b ∧
      ∀ e o, fam b → fam e → W.jointlyDeterminesEffect b e o → T.val.val.objectOccurrence b o →
        K.actsThroughFeature b e o a →
        ∃ k, K.isIdeaOfFeature k a ∧ T.val.val.perceivesOccurrenceIdea h k ∧ T.val.val.AdequateIdea k := by
  obtain ⟨b,_,j,body,finite,_,primary,rj,db,_⟩ := II13 U T H B P F O D h g hum act hg
  refine ⟨b,body,db,?_⟩
  intro e o fb fe joint occurs matching
  obtain ⟨i,repr,seen⟩ := II12ForPrimary U T H B P F O h g b hum act hg j primary rj finite o occurs
  exact II38AtAffection U T W L C S K fam a b e h o i common fb fe joint matching repr seen

/-- Common content across humans, not one numerically identical idea
    token in many minds. The bodily access condition remains explicit. -/
theorem II38c (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (L : InteractionLaws W) (A : InitialPhysicsLaws W)
    (M₀ : BodyMotionBridges W) (C : AffectionContent W)
    (S : CommonalityVocabulary T.val.val) (K : CommonNotionBridges T.val.val S C)
    (g : U.val.val.Thing) (hg : U.val.val.God g) :
    ∃ a, ∀ h, T.val.val.human h → U.val.val.Exists h →
      ∃ k, K.isIdeaOfFeature k a ∧ T.val.val.perceivesOccurrenceIdea h k ∧ T.val.val.AdequateIdea k := by
  obtain ⟨a,_,ext,all⟩ := bodyLemma2 U T W A M₀ g hg
  have common := K.b38cSharedExtensionGivesPartWholeFeature a ext (fun x hx => (all x hx).1)
  refine ⟨K.extensionFeature a,?_⟩
  intro h hum act
  obtain ⟨b,body,db,route⟩ := II39 U T H B P F O D W L C S K _ _ h g hum act hg common
  obtain ⟨e,o,be,joint,occur,matching⟩ := K.b38cAccessToAnAffectionThroughThisExtension
    h b a hum db body ext (all b body).1
  exact route e o body be joint occur matching

end Extended

structure DerivationBridges where
  followsInMind : List M.Idea → M.Idea → M.Thing → Prop
  followsQuaMind : List M.Idea → M.Idea → M.Thing → Prop
  b40ScopedDerivation :
    ∀ h ps q, followsInMind ps q h →
      (∀ p ∈ ps, N.divineIdeaQuaMind p h) → followsQuaMind ps q h
  b40ConclusionRemainsInMind :
    ∀ h ps q, followsQuaMind ps q h → N.divineIdeaQuaMind q h
  b40IntrinsicMarksPreserved :
    ∀ h ps q, followsQuaMind ps q h → ∀ mark, N.genuineIntrinsicIdeaMark mark →
      (∀ p ∈ ps, N.hasIntrinsicIdeaMark p mark) → N.hasIntrinsicIdeaMark q mark

namespace Extended
variable (U : EthicaPartI.ExtendedModel) (T : ExtendedModel U)
theorem II40 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (D : DerivationBridges T.val.val)
    (h : U.val.val.Thing) (hum : T.val.val.human h) (actual : U.val.val.Exists h)
    (ps : List U.val.val.Idea) (q : U.val.val.Idea)
    (derive : D.followsInMind ps q h)
    (prem : ∀ p ∈ ps, T.val.val.perceivesOccurrenceIdea h p ∧ T.val.val.AdequateIdea p) :
    T.val.val.perceivesOccurrenceIdea h q ∧ T.val.val.AdequateIdea q := by
  have equiv := (II11c U T H B P h hum actual).2
  have localDerivation := D.b40ScopedDerivation h ps q derive
    (fun p hp => (equiv p).mpr (prem p hp).1)
  exact ⟨(equiv q).mp (D.b40ConclusionRemainsInMind h ps q localDerivation),fun mark genuine =>
    D.b40IntrinsicMarksPreserved h ps q localDerivation mark genuine (fun p hp => (prem p hp).2 mark genuine)⟩
end Extended

/-- Agreement of both sources on a feature does not itself constrain
    whether a representation arising between them keeps that feature. -/
theorem commonPropertyMayBeLostInRepresentation :
    ∃ shares : Bool → Prop, ∃ retains : Bool → Prop,
      shares false ∧ shares true ∧ ¬ retains true :=
  ⟨fun _ => True,fun x => x = false,trivial,trivial,Bool.noConfusion⟩

/-- A finite lower bound for II.39c. Retain distinct content only
    when the counted notion tokens single out one feature each. -/
theorem II39cFeatureCardinality
    (featureIdea : M.Idea → M.Thing → Prop) (access : M.Idea → Prop)
    (availableFeature : M.Thing → Prop) (k : Nat)
    (distinct : AtLeast M.Thing k availableFeature)
    (available : ∀ a, availableFeature a → ∃ i, featureIdea i a ∧ access i ∧ N.AdequateIdea i)
    (distinguishes : ∀ i a b, featureIdea i a → featureIdea i b → a = b) :
    AtLeast M.Idea k (fun i => access i ∧ N.AdequateIdea i) := by
  classical
  obtain ⟨f,hf,inj⟩ := distinct
  let idea (a : Fin k) := Classical.choose (available (f a) (hf a))
  have spec (a : Fin k) := Classical.choose_spec (available (f a) (hf a))
  refine ⟨idea,fun a => (spec a).2,?_⟩
  intro a b same
  exact inj a b (distinguishes (idea a) (f a) (f b) (spec a).1 (same.symm ▸ (spec b).1))

/-- A causal consequence among ideas need not preserve even a single
    intrinsic mark when its transfer is not specified. -/
theorem causalSuccessionIsNotAdequacyClosure :
    ∃ follows : Bool → Bool → Prop, ∃ adequate : Bool → Prop,
      follows false true ∧ adequate false ∧ ¬ adequate true :=
  ⟨fun a b => a = false ∧ b = true,fun a => a = false,⟨rfl,rfl⟩,rfl,Bool.noConfusion⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II38c
#print axioms EthicaPartII.Extended.II39
#print axioms EthicaPartII.Extended.II40
