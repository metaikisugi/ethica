import Ethica.PartII.II43ToII45

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M) {V : BodyMotion N}

structure DivineKnowledgeBridges (Q : EssenceInvolvementBridges N)
    (S : CommonalityVocabulary N) (C : AffectionContent V) (K : CommonNotionBridges N S C) where
  divineEssenceFeature : M.Thing → M.Thing
  b46EssenceIsCommonAtBothScales :
    ∀ g j, Q.involvesEternalInfiniteDivineEssence j g →
      CommonInFamily N S N.Body (divineEssenceFeature g)
  b47AccessibleConcreteAffection :
    ∀ h b g, N.human h → N.directMindObject h b → N.Body b → M.God g →
      ∃ e o, N.Body e ∧ V.jointlyDeterminesEffect b e o ∧ N.objectOccurrence b o
  b46AffectionPreservesDivineAspect :
    ∀ g b e o, M.God g → N.Body b → N.Body e → V.jointlyDeterminesEffect b e o →
      K.actsThroughFeature b e o (divineEssenceFeature g)

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II46 (W : BodyMotion T.val.val) (L : InteractionLaws W) (C : AffectionContent W)
    (Q : EssenceInvolvementBridges T.val.val) (G : CommonalityVocabulary T.val.val)
    (K : CommonNotionBridges T.val.val G C) (D : DivineKnowledgeBridges T.val.val Q G C K)
    (g b e h : S.val.val.Thing) (o : S.val.val.Operation) (i j : S.val.val.Idea)
    (hg : S.val.val.God g) (body : T.val.val.Body b) (externalBody : T.val.val.Body e)
    (divine : Q.involvesEternalInfiniteDivineEssence j g)
    (joint : W.jointlyDeterminesEffect b e o)
    (repr : T.val.val.occurrenceRepresentedBy i b o) (seen : T.val.val.perceivesOccurrenceIdea h i) :
    ∃ k, K.isIdeaOfFeature k (D.divineEssenceFeature g) ∧
      T.val.val.perceivesOccurrenceIdea h k ∧ T.val.val.AdequateIdea k :=
  II38AtAffection S T W L C G K _ _ b e h o i
    (D.b46EssenceIsCommonAtBothScales g j divine) body externalBody joint
    (D.b46AffectionPreservesDivineAspect g b e o hg body externalBody joint) repr seen

theorem II47 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (L : InteractionLaws W) (C : AffectionContent W)
    (Q : EssenceInvolvementBridges T.val.val) (G : CommonalityVocabulary T.val.val)
    (K : CommonNotionBridges T.val.val G C) (E : DivineKnowledgeBridges T.val.val Q G C K)
    (h g : S.val.val.Thing) (hh : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ d k, S.val.val.God d ∧ K.isIdeaOfFeature k (E.divineEssenceFeature d) ∧
      T.val.val.perceivesOccurrenceIdea h k ∧ T.val.val.AdequateIdea k := by
  obtain ⟨b,_,j,body,finite,_,primary,rj,db,_⟩ := II13 S T H B P F O D h g hh actual hg
  obtain ⟨d,_,hd,_,_,divine⟩ := II45 S T Q j b finite rj
  obtain ⟨e,o,ext,joint,occ⟩ := E.b47AccessibleConcreteAffection h b d hh db body hd
  obtain ⟨i,repr,seen⟩ := II12ForPrimary S T H B P F O h g b hh actual hg j primary rj finite o occ
  obtain ⟨k,rep,pk,ad⟩ := II46 S T W L C Q G K E d b e h o i j hd body ext divine joint repr seen
  exact ⟨d,k,hd,rep,pk,ad⟩
end Extended

structure VolitionBridges where
  willsOperation : M.Thing → M.Operation → Prop
  affirmationMode : M.Thing → M.Thing → Prop
  independentVolitionalSource : M.Thing → M.Operation → Prop
  b48OperationIsDeterminate :
    ∀ h i o, N.primaryIdeaFor i h → willsOperation h o →
      M.DeterminateIn M.actualCase (N.ideaMode i) o
  b48IndependentSourceHasNoExternalDeterminer :
    ∀ h i o p, N.primaryIdeaFor i h → independentVolitionalSource h o →
      p ≠ N.ideaMode i → ¬ M.determinesThis p (N.ideaMode i) o
  b49JudgmentCoupledToOneConcept :
    ∀ h v, N.human h → affirmationMode h v →
      ∃ i, N.IdeaOfMind i h ∧ N.EssentialBySetting v (N.ideaMode i)
  b49ConstitutiveActNotAnExtraMode :
    ∀ h v i, affirmationMode h v → N.IdeaOfMind i h →
      N.EssentialByDoubleDependence v (N.ideaMode i) → v = N.ideaMode i
  b49ConceptHasConstitutiveJudgment :
    ∀ h i, N.IdeaOfMind i h → affirmationMode h (N.ideaMode i)

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II48 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (F : FiniteIdeaBridges T.val.val) (V : VolitionBridges T.val.val)
    (h : S.val.val.Thing) (hh : T.val.val.human h) (actual : S.val.val.Exists h)
    (o : S.val.val.Operation) (vol : V.willsOperation h o) :
    ¬ V.independentVolitionalSource h o ∧
    ∃ z : OperativeIdeaState T.val.val S.val.val.actualCase,
      T.val.val.primaryIdeaFor z.val.1 h ∧ z.val.2 = o ∧
      ∃ seq : Nat → OperativeIdeaState T.val.val S.val.val.actualCase,
        seq 0 = z ∧ ∀ n, FormalIdeaPredecessor T.val.val S.val.val.actualCase (seq (n+1)) (seq n) := by
  obtain ⟨i,b,primary,_,ri,finite⟩ := II11 S T H B h hh actual
  let z : OperativeIdeaState T.val.val S.val.val.actualCase :=
    ⟨(i,o),⟨b,ri,finite⟩,V.b48OperationIsDeterminate h i o primary vol⟩
  have ac := S.property.b13ActualCaseAdmissible
  obtain ⟨p,ne,_,det⟩ := II09OneStep S T F _ ac z
  exact ⟨fun ind => V.b48IndependentSourceHasNoExternalDeterminer h i o _ primary ind ne det,
    z,primary,rfl,II09FormalModeChain S T F _ ac z⟩

theorem II49 (V : VolitionBridges T.val.val) (h v : S.val.val.Thing)
    (hh : T.val.val.human h) (aff : V.affirmationMode h v) :
    ∃ i, T.val.val.IdeaOfMind i h ∧ v = T.val.val.ideaMode i := by
  obtain ⟨i,concept,hEss⟩ := V.b49JudgmentCoupledToOneConcept h v hh aff
  exact ⟨i,concept,V.b49ConstitutiveActNotAnExtraMode h v i aff concept
    ((T.val.property.d2 v (T.val.val.ideaMode i)).mp hEss)⟩

theorem II49c (V : VolitionBridges T.val.val) (h : S.val.val.Thing) (hh : T.val.val.human h) :
    ∀ v, V.affirmationMode h v ↔ ∃ i, T.val.val.IdeaOfMind i h ∧ v = T.val.val.ideaMode i := by
  intro v
  refine ⟨II49 S T V h v hh,?_⟩
  rintro ⟨i,concept,rfl⟩
  exact V.b49ConceptHasConstitutiveJudgment h i concept
end Extended

theorem inseparabilityDoesNotGiveIdentity :
    ∃ present conceived : Bool → Bool → Prop,
      (∀ w, (present w false ↔ present w true) ∧ (conceived w false ↔ conceived w true)) ∧
      (false : Bool) ≠ true :=
  ⟨fun w _ => w = true,fun w _ => w = true,fun _ => ⟨Iff.rfl,Iff.rfl⟩,Bool.noConfusion⟩
end EthicaPartII
#print axioms EthicaPartII.Extended.II46
#print axioms EthicaPartII.Extended.II47
#print axioms EthicaPartII.Extended.II48
#print axioms EthicaPartII.Extended.II49c
