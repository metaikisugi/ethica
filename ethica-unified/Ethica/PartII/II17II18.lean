import Ethica.PartII.II16

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M} {V : BodyMotion N}
variable (Q : HumanBodyVocabulary V)

/-- A body's condition at a time, an image's presentation, and the
    actual presence of its external object are different propositions. -/
structure ImaginationVocabulary (_ : HumanBodyVocabulary V) where
  affectAt : M.Thing → M.Thing → M.Operation → M.Time → Prop
  blocksPresence : M.Thing → M.Thing → M.Time → Prop
  presentsAsHere : M.Thing → M.Thing → M.Idea → M.Time → Prop
  returnedFromTrace : M.Thing → M.Thing → M.Time → Prop
  remembersAt : M.Thing → M.Thing → M.Time → Prop

variable (J : ImaginationVocabulary Q)
def ImaginesAt (h e : M.Thing) (t : M.Time) : Prop :=
  ∃ i, N.perceivesOccurrenceIdea h i ∧ J.presentsAsHere h e i t

structure ImaginationBridges (C : AffectionContent V) : Prop where
  b17OccurringAffectionUsesJointNature :
    ∀ b e o t, J.affectAt b e o t → V.jointlyDeterminesEffect b e o
  b17UnblockedInvolvingPerceptPresentsAsHere :
    ∀ h b e o i t, N.directMindObject h b → J.affectAt b e o t →
      ¬ J.blocksPresence h e t → N.perceivesOccurrenceIdea h i →
      N.occurrenceRepresentedBy i b o → C.ideaInvolvesBodyNature i e →
      J.presentsAsHere h e i t
  b17RepeatedSurfaceReplayRestoresTheSameKindOfAffection :
    ∀ b p q e o₁ o₂ t,
      Q.surfaceChangesOnRepeatedImpact e p q → Q.impressesTraceOf q p e →
      J.returnedFromTrace b e t →
      V.reflectionContinuesMotion o₁ → V.equalityOfIncidentAndReflectedAngle o₁ →
      V.reflectionContinuesMotion o₂ → V.equalityOfIncidentAndReflectedAngle o₂ →
      ∃ o, J.affectAt b e o t

def LearnedTogether (b e d : M.Thing) : Prop :=
  ∃ t o p, J.affectAt b e o t ∧ J.affectAt b d p t

structure AssociationBridges : Prop where
  b18ReplayOfOneCuesOtherDisposition :
    ∀ b e d t, LearnedTogether Q J b e d → e ≠ d → J.returnedFromTrace b e t →
      ∃ o, J.affectAt b d o t
  b18AssociatedPresentationIsRecall :
    ∀ h b e d t, N.directMindObject h b → LearnedTogether Q J b e d →
      e ≠ d → J.returnedFromTrace b e t → ImaginesAt Q J h d t → J.remembersAt h d t

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)
variable (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
variable (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
variable (O : ObjectOccurrenceBridges T.val.val)
variable (W : BodyMotion T.val.val) (U : HumanBodyVocabulary W)
variable (L : InteractionLaws W) (C : AffectionContent W) (I : ImaginationVocabulary U)
variable (K : ImaginationBridges U I C)

include H B P F O L K in
theorem II17 (h g b e : S.val.val.Thing) (hum : T.val.val.human h)
    (actual : S.val.val.Exists h) (hg : S.val.val.God g) (body : T.val.val.Body b)
    (other : T.val.val.Body e) (bd : T.val.val.directMindObject h b)
    (j : S.val.val.Idea) (primary : T.val.val.primaryIdeaFor j h)
    (rj : S.val.val.ideatum j = .existence b) (hb : S.val.val.FiniteDeterminate b)
    (o : S.val.val.Operation) (t : S.val.val.Time)
    (aff : I.affectAt b e o t) (unblocked : ¬ I.blocksPresence h e t) :
    ImaginesAt U I h e t := by
  have joint := K.b17OccurringAffectionUsesJointNature b e o t aff
  obtain ⟨i,repr,perc⟩ := II12ForPrimary S T H B P F O h g b hum actual hg j primary rj hb o
    (C.b16AffectionMakesBodilyOccurrence b e o body other joint)
  have ext := (II16 S T W L C b e o i joint repr).2
  exact ⟨i,perc,K.b17UnblockedInvolvingPerceptPresentsAsHere h b e o i t bd aff unblocked perc repr ext⟩

include H B P F O L K in
theorem II17cTrace (Six : SixBodyPostulates U)
    (h g b e p q : S.val.val.Thing) (hum : T.val.val.human h)
    (actual : S.val.val.Exists h) (hg : S.val.val.God g) (body : T.val.val.Body b)
    (other : T.val.val.Body e) (diff : e ≠ b) (bd : T.val.val.directMindObject h b)
    (j : S.val.val.Idea) (primary : T.val.val.primaryIdeaFor j h)
    (rj : S.val.val.ideatum j = .existence b) (hb : S.val.val.FiniteDeterminate b)
    (bp : U.bodyPartOf p b) (bq : U.bodyPartOf q b)
    (fluid : U.fluidPart p) (soft : U.softPart q)
    (repeatImpact : U.repeatedlyDrivesPartInto e p q)
    (o₁ o₂ : S.val.val.Operation) (t : S.val.val.Time)
    (initial : W.impactAgainstImmovableBody p q o₁) (again : W.impactAgainstImmovableBody p q o₂)
    (replay : I.returnedFromTrace b e t) (unblocked : ¬ I.blocksPresence h e t)
    (absent : ¬ S.val.val.existsAtTime S.val.val.actualCase t e) :
    (¬ S.val.val.existsAtTime S.val.val.actualCase t e) ∧ ImaginesAt U I h e t := by
  obtain ⟨surface,trace⟩ := Six.post5RepeatedImpactChangesSurfaceAndImpressesTrace
    h b p q e hum bd body bp bq fluid soft other diff repeatImpact
  obtain ⟨r₁,a₁⟩ := L.ax2Reflection p q o₁ initial
  obtain ⟨r₂,a₂⟩ := L.ax2Reflection p q o₂ again
  obtain ⟨o,aff⟩ := K.b17RepeatedSurfaceReplayRestoresTheSameKindOfAffection b p q e o₁ o₂ t
    surface trace replay r₁ a₁ r₂ a₂
  exact ⟨absent,II17 S T H B P F O W U L C I K h g b e hum actual hg body other bd
    j primary rj hb o t aff unblocked⟩

include H B P F O L K in
theorem II18 (A : AssociationBridges U I)
    (h g b e d : S.val.val.Thing) (hum : T.val.val.human h)
    (actual : S.val.val.Exists h) (hg : S.val.val.God g)
    (body : T.val.val.Body b) (other : T.val.val.Body d)
    (bd : T.val.val.directMindObject h b)
    (j : S.val.val.Idea) (primary : T.val.val.primaryIdeaFor j h)
    (rj : S.val.val.ideatum j = .existence b) (hb : S.val.val.FiniteDeterminate b)
    (t : S.val.val.Time) (learned : LearnedTogether U I b e d) (diff : e ≠ d)
    (replay : I.returnedFromTrace b e t) (unblocked : ¬ I.blocksPresence h d t) :
    I.remembersAt h d t := by
  obtain ⟨o,aff⟩ := A.b18ReplayOfOneCuesOtherDisposition b e d t learned diff replay
  have picture := II17 S T H B P F O W U L C I K h g b d hum actual hg body other bd
    j primary rj hb o t aff unblocked
  exact A.b18AssociatedPresentationIsRecall h b e d t bd learned diff replay picture

end Extended

/-- Two simultaneous old affections and a later replay of one do not
    ensure replay of the other under no assumptions on traces. -/
theorem coexistenceDoesNotForceCrossCue :
    ∃ affected : Bool → Bool → Prop,
      affected false false ∧ affected true false ∧ affected false true ∧ ¬ affected true true :=
  ⟨fun body time => body = false ∨ time = false,
    .inl rfl,.inr rfl,.inl rfl,fun h => h.elim Bool.noConfusion Bool.noConfusion⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II17
#print axioms EthicaPartII.Extended.II17cTrace
#print axioms EthicaPartII.Extended.II18
#print axioms EthicaPartII.coexistenceDoesNotForceCrossCue
