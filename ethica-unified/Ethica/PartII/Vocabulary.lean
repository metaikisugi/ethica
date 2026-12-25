import Ethica.Vocabulary

/- The Part II record reuses all of the object, attribute, idea, time,
   operation, and actual-case carriers of the ONE Part I interpretation.
   Its intrinsic case type describes a nature alone, not an alternative
   formulation of the complete causal order. -/
namespace EthicaPartII
universe u

structure Vocabulary (M : EthicaPartI.{u}) where
  IntrinsicCase : Type u
  intrinsicCaseAdmissible : IntrinsicCase → Prop
  intrinsicExists : IntrinsicCase → M.Thing → Prop
  intrinsicConceptAvailable : IntrinsicCase → M.Thing → Prop
  extendsAttribute : M.Attribute → Prop
  human : M.Thing → Prop
  mind : M.Thing → Prop
  thinks : M.Thing → Prop
  formsConcept : M.Thing → M.Idea → Prop
  conceptFollowsThinking : M.Thing → M.Idea → Prop
  mindActsInConcept : M.Thing → M.Idea → Prop
  seeminglyReceivesFromIdeatum : M.Thing → M.Idea → Prop
  genuineIntrinsicIdeaMark : M.Idea → Prop
  hasIntrinsicIdeaMark : M.Idea → M.Idea → Prop
  timeNoLater : M.Time → M.Time → Prop
  intrinsicNatureFixesDurationEnd : M.Thing → Prop
  causesExistenceAlsoFixesDurationEnd : M.Thing → M.Thing → Prop
  morePerfection : M.Thing → M.Thing → Prop
  jointlyProduces : List M.Thing → M.Operation → EthicaTarget M.Thing M.Operation → Prop
  nonIdeaThoughtOf : M.Thing → M.Thing → Prop -- mode, individual
  affectionOfMind : M.Thing → M.Thing → Prop -- affect, individual
  affectIdeatum : M.Thing → EthicaTarget M.Thing M.Operation → Prop
  ideaHeldBy : M.Idea → M.Thing → Prop -- idea, individual
  sensedAffection : M.Thing → M.Thing → M.Thing → Prop -- human, body, affection
  sensesOrPerceives : M.Thing → M.Thing → Prop
  particularThought : M.Thing → Prop
  particularExtension : M.Thing → Prop
  ideaMode : M.Idea → M.Thing -- formal being of the idea, not its ideatum
  comprehensiveIdeaOf : M.Idea → M.Thing → Prop
  comprehensiveContent : M.Idea → M.Thing → Prop
  conceptInvolvesAttribute : M.Thing → M.Attribute → Prop
  formalEssenceInAttribute : M.Thing → M.Attribute → Prop
  objectiveIncludedIn : M.Idea → M.Idea → Prop -- part, whole
  ideaRepresentsTemporalExistence : M.Idea → M.Thing → Prop
  ideaConnection : M.Idea → M.Idea → Prop -- antecedent, consequent
  objectOccurrence : M.Thing → M.Operation → Prop := fun _ _ => False
  occurrenceRepresentedBy : M.Idea → M.Thing → M.Operation → Prop := fun _ _ _ => False
  primaryIdeaFor : M.Idea → M.Thing → Prop := fun _ _ => False
  partOfInfiniteIntellect : M.Thing → Prop := fun _ => False
  divineIdeaQuaMind : M.Idea → M.Thing → Prop := fun _ _ => False
  perceivesOccurrenceIdea : M.Thing → M.Idea → Prop := fun _ _ => False
  directMindObject : M.Thing → M.Thing → Prop := fun _ _ => False
  humanComposedOf : M.Thing → M.Thing → M.Idea → Prop := fun _ _ _ => False
  formalCauseAsAttribute : M.Thing → M.Attribute → EthicaTarget M.Thing M.Operation → Prop

end EthicaPartII
