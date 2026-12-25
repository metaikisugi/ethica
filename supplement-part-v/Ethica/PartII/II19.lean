import Ethica.PartII.ImaginationScholia

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M} {V : BodyMotion N}

structure BodyKnowledge (Q : HumanBodyVocabulary V) (C : AffectionContent V) (J : ImaginationVocabulary Q) where
  knowsPresentOwnBody : M.Thing → M.Thing → Prop
  directBodyKnowledge : M.Thing → M.Thing → Prop
  bodilyAffectionEvidence : M.Thing → M.Thing → M.Idea → Prop
  b19RenewingBodyProvidesLinkedRepresentation :
    ∀ b p, N.Body b → Q.continuouslyDependsForRenewal b p →
      M.causes p (.existence b) ∧ ∃ i, M.ideatum i = .existence p
  b19RenewalScopeNotMindAlone :
    ∀ h b j p i, N.primaryIdeaFor j h → M.ideatum j = .existence b →
      Q.continuouslyDependsForRenewal b p → M.ideatum i = .existence p →
      N.ideaConnection i j → ¬ N.divineIdeaQuaMind j h
  b19DirectKnowledgeRequiresConstitutivePercept :
    ∀ h b j, N.primaryIdeaFor j h → M.ideatum j = .existence b →
      directBodyKnowledge h b → N.perceivesOccurrenceIdea h j
  b19ChannelsExhaustOwnBodyKnowledge :
    ∀ h b, N.human h → N.directMindObject h b → knowsPresentOwnBody h b →
      directBodyKnowledge h b ∨ ∃ i, bodilyAffectionEvidence h b i
  b19PerceivedAffectionRevealsPresentOwnBody :
    ∀ h b e o i t, N.directMindObject h b → J.affectAt b e o t →
      N.occurrenceRepresentedBy i b o → N.perceivesOccurrenceIdea h i →
      C.ideaInvolvesBodyNature i b →
      bodilyAffectionEvidence h b i ∧ knowsPresentOwnBody h b

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II19 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (U : HumanBodyVocabulary W) (Six : SixBodyPostulates U)
    (C : AffectionContent W)
    (I : ImaginationVocabulary U) (K : BodyKnowledge U C I)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b, T.val.val.Body b ∧ T.val.val.directMindObject h b ∧
      ¬ K.directBodyKnowledge h b ∧
      (K.knowsPresentOwnBody h b → ∃ i, K.bodilyAffectionEvidence h b i) := by
  obtain ⟨b,_,j,body,_,_,primary,rj,db,_⟩ := II13 S T H B P F O D h g hum actual hg
  obtain ⟨select,renew,_⟩ := Six.post4NeedsManyRenewingBodies h b hum db body
  let zero : Fin U.minDiversity :=
    ⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 2) Six.nontrivialDiversity⟩
  have supported := (renew zero).2.2
  obtain ⟨cause,i,ri⟩ := K.b19RenewingBodyProvidesLinkedRepresentation b (select zero) body supported
  have edge := (II07 S T (select zero) b i j ri rj).mp cause
  have outside := K.b19RenewalScopeNotMindAlone h b j (select zero) i primary rj supported ri edge
  have notDirect : ¬ K.directBodyKnowledge h b := fun kd =>
    outside (((II11c S T H B P h hum actual).2 j).mpr
      (K.b19DirectKnowledgeRequiresConstitutivePercept h b j primary rj kd))
  exact ⟨b,body,db,notDirect,fun known =>
    (K.b19ChannelsExhaustOwnBodyKnowledge h b hum db known).resolve_left notDirect⟩

/-- Sufficiency of mediated access at a particular lived bodily
    event. The body's constitutive idea is not assumed to be perceived. -/
theorem II19ViaAffection (H : HumanEssenceBridges T.val.val)
    (B : MindConstitutionBridges T.val.val) (P : MindPartBridges T.val.val)
    (F : FiniteIdeaBridges T.val.val) (O : ObjectOccurrenceBridges T.val.val)
    (W : BodyMotion T.val.val) (U : HumanBodyVocabulary W)
    (L : InteractionLaws W) (C : AffectionContent W)
    (I : ImaginationVocabulary U) (K : BodyKnowledge U C I)
    (h g b e : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) (db : T.val.val.directMindObject h b)
    (body : T.val.val.Body b) (ext : T.val.val.Body e)
    (j : S.val.val.Idea) (hp : T.val.val.primaryIdeaFor j h)
    (rj : S.val.val.ideatum j = .existence b) (fb : S.val.val.FiniteDeterminate b)
    (o : S.val.val.Operation) (t : S.val.val.Time)
    (aff : I.affectAt b e o t) (joint : W.jointlyDeterminesEffect b e o) :
    ∃ i, K.bodilyAffectionEvidence h b i ∧ K.knowsPresentOwnBody h b := by
  obtain ⟨i,repr,perc⟩ := II12ForPrimary S T H B P F O h g b hum actual hg j hp rj fb o
    (C.b16AffectionMakesBodilyOccurrence b e o body ext joint)
  exact ⟨i,K.b19PerceivedAffectionRevealsPresentOwnBody h b e o i t db aff repr perc
    (II16 S T W L C b e o i joint repr).1⟩

end Extended

/-- The missing direct route does not alone prove mediation through
    the nominated channel. An otherwise unclassified channel can remain. -/
theorem noDirectAccessIsNotOnlyMediatedAccess :
    ∃ available : Fin 3 → Prop, ¬ available 0 ∧ ¬ available 1 ∧ available 2 :=
  ⟨fun i => i.val = 2,by decide,by decide,rfl⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II19
#print axioms EthicaPartII.Extended.II19ViaAffection
