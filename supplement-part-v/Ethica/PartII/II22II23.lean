import Ethica.PartII.II20II21

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M)

structure MetaperceptionBridges (R : ReflectiveBridges N) : Prop where
  b22AffectionPerceptHasActualReflectiveIdea :
    ∀ h b o i, N.directMindObject h b → N.occurrenceRepresentedBy i b o →
      N.perceivesOccurrenceIdea h i →
      ∃ k, M.ideatum k = .existence (N.ideaMode i) ∧ M.Exists (N.ideaMode k)
  b22ReflectiveScopeIsSameSubject :
    ∀ h b o j r i k, N.directMindObject h b → N.primaryIdeaFor j h →
      R.unionOfIdeaAndThing j b → M.ideatum r = .existence (N.ideaMode j) →
      R.unionOfIdeaAndThing r (N.ideaMode j) →
      N.occurrenceRepresentedBy i b o → N.divineIdeaQuaMind i h →
      M.ideatum k = .existence (N.ideaMode i) → M.Exists (N.ideaMode k) →
      N.divineIdeaQuaMind k h

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II22 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (R : ReflectiveBridges T.val.val) (K : MetaperceptionBridges T.val.val R)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b, T.val.val.directMindObject h b ∧
      ∀ o, T.val.val.objectOccurrence b o →
        ∃ i k, T.val.val.occurrenceRepresentedBy i b o ∧
          T.val.val.perceivesOccurrenceIdea h i ∧
          S.val.val.ideatum k = .existence (T.val.val.ideaMode i) ∧
          T.val.val.perceivesOccurrenceIdea h k := by
  obtain ⟨b,j,db,primary,rj,ju,r,rr,_,ru⟩ := II21 S T H B P F O D R h g hum actual hg
  obtain ⟨_,_,_,finite⟩ := D.b13DirectObjectHasFiniteConstitutiveIdea h b db
  refine ⟨b,db,?_⟩
  intro o occur
  obtain ⟨i,repr,perc⟩ := II12ForPrimary S T H B P F O h g b hum actual hg j primary rj finite o occur
  obtain ⟨k,rk,ak⟩ := K.b22AffectionPerceptHasActualReflectiveIdea h b o i db repr perc
  have eqscope := (II11c S T H B P h hum actual).2
  have divine := K.b22ReflectiveScopeIsSameSubject h b o j r i k db primary ju rr ru repr
    ((eqscope i).mpr perc) rk ak
  exact ⟨i,k,repr,perc,rk,(eqscope k).mp divine⟩

end Extended

structure SelfKnowledge {V : BodyMotion N} (Q : HumanBodyVocabulary V) (C : AffectionContent V)
    (J : ImaginationVocabulary Q) (K : BodyKnowledge Q C J) where
  knowsSelf : M.Thing → Prop
  directSelfKnowledge : M.Thing → Prop
  b23AlignedDirectScope :
    ∀ h b, N.directMindObject h b → directSelfKnowledge h → K.directBodyKnowledge h b
  b23SelfKnowledgeIsDirectOrThroughBodilyAffection :
    ∀ h b, N.directMindObject h b → knowsSelf h →
      directSelfKnowledge h ∨ ∃ o i, N.objectOccurrence b o ∧
        N.occurrenceRepresentedBy i b o ∧ N.perceivesOccurrenceIdea h i
  b23ReflectionOnBodilyAffectionCountsAsSelfKnowledge :
    ∀ h b o i k, N.directMindObject h b → N.occurrenceRepresentedBy i b o →
      N.perceivesOccurrenceIdea h i → C.ideaInvolvesBodyNature i b →
      M.ideatum k = .existence (N.ideaMode i) → N.perceivesOccurrenceIdea h k →
      knowsSelf h

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II23 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (Q : HumanBodyVocabulary W) (Six : SixBodyPostulates Q)
    (C : AffectionContent W) (J : ImaginationVocabulary Q)
    (K : BodyKnowledge Q C J) (E : SelfKnowledge T.val.val Q C J K)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b, T.val.val.directMindObject h b ∧
      ¬ E.directSelfKnowledge h ∧
      (E.knowsSelf h → ∃ o i, T.val.val.objectOccurrence b o ∧
        T.val.val.occurrenceRepresentedBy i b o ∧ T.val.val.perceivesOccurrenceIdea h i) := by
  obtain ⟨b,_,db,notDirect,_⟩ := II19 S T H B P F O D W Q Six C J K h g hum actual hg
  have notSelf : ¬ E.directSelfKnowledge h :=
    fun a => notDirect (E.b23AlignedDirectScope h b db a)
  exact ⟨b,db,notSelf,fun ks =>
    (E.b23SelfKnowledgeIsDirectOrThroughBodilyAffection h b db ks).resolve_left notSelf⟩

theorem II23ViaReflection (H : HumanEssenceBridges T.val.val)
    (B : MindConstitutionBridges T.val.val) (P : MindPartBridges T.val.val)
    (F : FiniteIdeaBridges T.val.val) (O : ObjectOccurrenceBridges T.val.val)
    (D : MindBodyBridges T.val.val) (R : ReflectiveBridges T.val.val)
    (M₀ : MetaperceptionBridges T.val.val R)
    (W : BodyMotion T.val.val) (L : InteractionLaws W)
    (Q : HumanBodyVocabulary W) (C : AffectionContent W) (J : ImaginationVocabulary Q)
    (K : BodyKnowledge Q C J) (E : SelfKnowledge T.val.val Q C J K)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b, T.val.val.directMindObject h b ∧
      ∀ e o, W.jointlyDeterminesEffect b e o → T.val.val.objectOccurrence b o → E.knowsSelf h := by
  obtain ⟨b,db,meta⟩ := II22 S T H B P F O D R M₀ h g hum actual hg
  refine ⟨b,db,?_⟩
  intro e o joint occur
  obtain ⟨i,k,repr,pi,rk,pk⟩ := meta o occur
  exact E.b23ReflectionOnBodilyAffectionCountsAsSelfKnowledge h b o i k db repr pi
    (II16 S T W L C b e o i joint repr).1 rk pk

end Extended

/-- Existence of a first-order and a higher-order idea does not imply
    that the subject perceiving the first also perceives the second. -/
theorem actualReflectionDoesNotForceSubjectAccess :
    ∃ actual seen : Bool → Prop,
      actual false ∧ actual true ∧ seen false ∧ ¬ seen true :=
  ⟨fun _ => True,fun i => i = false,trivial,trivial,rfl,Bool.noConfusion⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II22
#print axioms EthicaPartII.Extended.II23
#print axioms EthicaPartII.Extended.II23ViaReflection
