import Ethica.PartIII.Persistence
import Ethica.PartII.II22II23

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} {A : EthicaPartIII.Vocabulary N}

structure AwarenessBridges (C : ConatusVocabulary A) where
  awareOfPersistence : M.Thing → Prop
  tendsQuaIdea : M.Thing → M.Idea → Prop
  b09EssenceProfilePersistsInBothKinds :
    ∀ h i, N.perceivesOccurrenceIdea h i → C.SameOperativeProfile h →
      (N.AdequateIdea i → tendsQuaIdea h i) ∧
      (¬ N.AdequateIdea i → tendsQuaIdea h i)
  b09SelfAwarenessTransfersToEffort :
    ∀ h, C.SameOperativeProfile h →
      (∀ b, N.directMindObject h b → ∃ o i, N.objectOccurrence b o ∧
        N.occurrenceRepresentedBy i b o ∧ N.perceivesOccurrenceIdea h i) →
      awareOfPersistence h

structure BodilyExclusionBridges (C : ConatusVocabulary A) where
  excludesExistence : M.Idea → M.Thing → Prop
  contraryToMind : M.Idea → M.Thing → Prop
  b10ExclusionHasDestroyingObject :
    ∀ b i, excludesExistence i b → ∃ d, M.ideatum i = .existence d ∧ C.destroys d b
  b10ScopedPerceptionWouldRequireCooccurrence :
    ∀ h b i d, N.directMindObject h b → N.perceivesOccurrenceIdea h i →
      M.ideatum i = .existence d → ∃ w, C.cooccursInBearer d b w
  b10PrimaryIdeaAndEffortExplainOpposition :
    ∀ h b j i, N.primaryIdeaFor j h → M.ideatum j = .existence b →
      C.SameOperativeProfile h → excludesExistence i b → contraryToMind i h

structure ParallelPowerBridges (A : EthicaPartIII.Vocabulary N) where
  thinkingCapacity : M.Thing → M.Time → Nat
  supportsThinking : M.Idea → M.Thing → Prop
  hampersThinking : M.Idea → M.Thing → Prop
  b11PreservesComparisonAndSupport :
    ∀ h b e i j t v, N.directMindObject h b → M.ideatum j = .existence b →
      A.isBodilyModificationOf e b → A.ideaOfModification i e → N.ideaConnection i j →
      (A.capacityAt b t < A.capacityAt b v → thinkingCapacity h t < thinkingCapacity h v) ∧
      (A.capacityAt b v < A.capacityAt b t → thinkingCapacity h v < thinkingCapacity h t) ∧
      (A.supportsExercise e b → supportsThinking i h) ∧ (A.impedesExercise e b → hampersThinking i h)

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} (C : ConatusVocabulary A)
variable (B : C.ConatusBridges)
include B

theorem III09 (D : PersistenceBridges C) (U : AwarenessBridges C)
    (H : HumanEssenceBridges T.val.val) (J₀ : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (Z : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (Q : HumanBodyVocabulary W) (Six : SixBodyPostulates Q)
    (K₀ : AffectionContent W) (J : ImaginationVocabulary Q)
    (K : BodyKnowledge Q K₀ J) (E : SelfKnowledge T.val.val Q K₀ J K)
    (h g : S.val.val.Thing) (hh : T.val.val.human h) (ah : S.val.val.Exists h)
    (ng : ∀ g', S.val.val.God g' → h ≠ g') (hg : S.val.val.God g)
    (self : E.knowsSelf h) :
    (∀ i, T.val.val.perceivesOccurrenceIdea h i →
      (T.val.val.AdequateIdea i → U.tendsQuaIdea h i) ∧
      (¬ T.val.val.AdequateIdea i → U.tendsQuaIdea h i)) ∧
    (∀ t, ¬ D.intrinsicTerminationAt h t) ∧ U.awareOfPersistence h := by
  classical
  have profile := (III07 S T C B h ah ng).1
  obtain ⟨b,db,_,viaAffection⟩ := EthicaPartII.Extended.II23 S T H J₀ P F O Z W Q Six K₀ J K E h g hh ah hg
  refine ⟨fun i seen => U.b09EssenceProfilePersistsInBothKinds h i seen profile,
    (III08 S T C B D h ah ng).1,?_⟩
  apply U.b09SelfAwarenessTransfersToEffort h profile
  intro b' db'
  obtain ⟨body,_,_,_,_,_,_,_,unique⟩ := EthicaPartII.Extended.II13 S T H J₀ P F O Z h g hh ah hg
  simpa only [(unique.2 b' db').trans (unique.2 b db).symm] using viaAffection self

theorem III10 (U : BodilyExclusionBridges C)
    (H : HumanEssenceBridges T.val.val) (J : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (Z : MindBodyBridges T.val.val)
    (h g : S.val.val.Thing) (hh : T.val.val.human h) (ah : S.val.val.Exists h)
    (ng : ∀ g', S.val.val.God g' → h ≠ g') (hg : S.val.val.God g) :
    ∃ b, T.val.val.directMindObject h b ∧
      ∀ i, U.excludesExistence i b → ¬ T.val.val.perceivesOccurrenceIdea h i ∧ U.contraryToMind i h := by
  obtain ⟨b,_,j,_,_,_,primary,rep,db,_⟩ := EthicaPartII.Extended.II13 S T H J P F O Z h g hh ah hg
  exact ⟨b,db,fun i excludes =>
    let ⟨d,target,kill⟩ := U.b10ExclusionHasDestroyingObject b i excludes
    ⟨fun seen => III05 S T C B d b kill (U.b10ScopedPerceptionWouldRequireCooccurrence h b i d db seen target),
     U.b10PrimaryIdeaAndEffortExplainOpposition h b j i primary rep (III07 S T C B h ah ng).1 excludes⟩⟩

omit B in
theorem III11 (U : ParallelPowerBridges A)
    (h b e : S.val.val.Thing) (i j : S.val.val.Idea) (t v : S.val.val.Time)
    (db : T.val.val.directMindObject h b) (rj : S.val.val.ideatum j = .existence b)
    (ri : S.val.val.ideatum i = .existence e) (change : A.isBodilyModificationOf e b)
    (idea : A.ideaOfModification i e) (edge : S.val.val.causes e (.existence b)) :
    (A.capacityAt b t < A.capacityAt b v → U.thinkingCapacity h t < U.thinkingCapacity h v) ∧
    (A.capacityAt b v < A.capacityAt b t → U.thinkingCapacity h v < U.thinkingCapacity h t) ∧
    (A.supportsExercise e b → U.supportsThinking i h) ∧ (A.impedesExercise e b → U.hampersThinking i h) :=
  U.b11PreservesComparisonAndSupport h b e i j t v db rj change idea ((EthicaPartII.Extended.II07 S T e b i j ri rj).mp edge)

end Extended

theorem sharedCausalOrderDoesNotGiveSharedCapacityDirection :
    ∃ bodily mentally : Bool → Nat, ∃ bodyEdge ideaEdge : Bool → Bool → Prop,
      (∀ x y, bodyEdge x y ↔ ideaEdge x y) ∧ bodyEdge false true ∧
      bodily false < bodily true ∧ mentally true < mentally false :=
  ⟨fun x => if x then 1 else 0, fun x => if x then 0 else 1,
    fun x y => x = false ∧ y = true, fun x y => x = false ∧ y = true,
    fun _ _ => Iff.rfl, ⟨rfl,rfl⟩, by decide, by decide⟩

end EthicaPartIII
#print axioms EthicaPartIII.Extended.III09
#print axioms EthicaPartIII.Extended.III10
#print axioms EthicaPartIII.Extended.III11
