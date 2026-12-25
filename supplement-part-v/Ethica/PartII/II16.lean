import Ethica.PartII.II15

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M}

structure AffectionContent (V : BodyMotion N) : Type where
  ideaInvolvesBodyNature : M.Idea → M.Thing → Prop
  b16ParticipantIsKnowledgeRelevantCause :
    ∀ x y c o, V.jointlyDeterminesEffect x y o →
      (c = x ∨ c = y) → V.participatesInEffectNature c o → M.causes c (.operation x o)
  b16KnowledgeDependenceYieldsContent :
    ∀ x c o i, N.occurrenceRepresentedBy i x o → M.dependsForKnowledge (.operation x o) c →
      M.includesInKnowledge (.operation x o) c → ideaInvolvesBodyNature i c
  b16AffectionMakesBodilyOccurrence :
    ∀ x y o, N.Body x → N.Body y → V.jointlyDeterminesEffect x y o → N.objectOccurrence x o

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II16 (W : BodyMotion T.val.val) (L : InteractionLaws W) (C : AffectionContent W)
    (x y : S.val.val.Thing) (o : S.val.val.Operation) (i : S.val.val.Idea)
    (joint : W.jointlyDeterminesEffect x y o) (repr : T.val.val.occurrenceRepresentedBy i x o) :
    C.ideaInvolvesBodyNature i x ∧ C.ideaInvolvesBodyNature i y := by
  obtain ⟨px,py⟩ := L.ax1BothNaturesParticipate x y o joint
  have content (c : S.val.val.Thing) (same : c = x ∨ c = y)
      (part : W.participatesInEffectNature c o) : C.ideaInvolvesBodyNature i c := by
    have cause := C.b16ParticipantIsKnowledgeRelevantCause x y c o joint same part
    obtain ⟨depends,includes⟩ := EthicaPartI.Core.A4 S.val c (.operation x o) cause
    exact C.b16KnowledgeDependenceYieldsContent x c o i repr depends includes
  exact ⟨content x (.inl rfl) px,content y (.inr rfl) py⟩

/-- Pointwise part of the first corollary. Many modification modes
    do not by themselves count many numerical external bodies. -/
theorem II16c1Pointwise (H : HumanEssenceBridges T.val.val)
    (B : MindConstitutionBridges T.val.val) (P : MindPartBridges T.val.val)
    (F : FiniteIdeaBridges T.val.val) (O : ObjectOccurrenceBridges T.val.val)
    (D : MindBodyBridges T.val.val) (W : BodyMotion T.val.val)
    (L : InteractionLaws W) (C : AffectionContent W)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b, T.val.val.Body b ∧ T.val.val.directMindObject h b ∧
      ∀ e o, T.val.val.Body e → e ≠ b → W.jointlyDeterminesEffect b e o →
        ∃ i, T.val.val.occurrenceRepresentedBy i b o ∧ T.val.val.perceivesOccurrenceIdea h i ∧
          C.ideaInvolvesBodyNature i b ∧ C.ideaInvolvesBodyNature i e := by
  obtain ⟨b,_,j,body,finite,_,hp,rj,db,_⟩ := II13 S T H B P F O D h g hum actual hg
  refine ⟨b,body,db,?_⟩
  intro e o be _ joint
  obtain ⟨i,repr,perc⟩ := II12ForPrimary S T H B P F O h g b hum actual hg j hp rj finite o
    (C.b16AffectionMakesBodilyOccurrence b e o body be joint)
  exact ⟨i,repr,perc,II16 S T W L C b e o i joint repr⟩

end Extended

/-- Countermodel to the jump from involvement of both natures to a
    *strictly greater* indication of the body's own constitution.
    Scores are only an explicit test interpretation of "more". -/
theorem involvementDoesNotOrderDiagnosticity :
    ∃ involved : Bool → Prop, ∃ score : Bool → Nat,
      involved false ∧ involved true ∧ ¬ score true < score false :=
  ⟨fun _ => True,fun _ => 1,trivial,trivial,by decide⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II16
#print axioms EthicaPartII.Extended.II16c1Pointwise
#print axioms EthicaPartII.involvementDoesNotOrderDiagnosticity
