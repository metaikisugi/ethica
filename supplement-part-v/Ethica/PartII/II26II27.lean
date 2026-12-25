import Ethica.PartII.II24II25

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M} {V : BodyMotion N}

structure ExternalPerceptionBridges (U : HumanBodyVocabulary V) (J : ImaginationVocabulary U) : Prop where
  b26PresentedThingLinksToIdeaOfThisBody :
    ∀ h b e t j, N.directMindObject h b → e ≠ b →
      N.primaryIdeaFor j h → M.ideatum j = .existence b → ImaginesAt U J h e t →
      ∃ k, M.ideatum k = .existence e ∧ N.ideaConnection k j
  b26CauseBelongsToBodilyAffectionHistory :
    ∀ h b e t j, N.directMindObject h b → M.ideatum j = .existence b → e ≠ b →
      M.causes e (.existence b) → ImaginesAt U J h e t →
      ∃ o i, V.jointlyDeterminesEffect b e o ∧ N.occurrenceRepresentedBy i b o ∧
        N.perceivesOccurrenceIdea h i ∧ J.presentsAsHere h e i t

structure OwnBodyScopeBridges (C : AffectionContent V) (E : ExplanationScope N) : Prop where
  b27BodyAsIndividualHasAlternativeCausalState :
    ∀ b e o i, V.jointlyDeterminesEffect b e o → N.occurrenceRepresentedBy i b o →
      ∃ j p, M.ideatum j = .existence b ∧ M.FiniteDeterminate b ∧
         M.DeterminateIn M.actualCase (N.ideaMode j) p
  b27AlternativeBodyExplanationNotGivenInTheAffection :
    ∀ (b : M.Thing) (i j : M.Idea) (q : OperativeIdeaState N M.actualCase),
      C.ideaInvolvesBodyNature i b → M.ideatum j = .existence b →
      M.causes (N.ideaMode q.val.1) (.existence (N.ideaMode j)) →
      ∃ c, E.requiredToExplain b c ∧ ¬ E.availableInIdea i c

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II26 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (U : HumanBodyVocabulary W)
    (J : ImaginationVocabulary U) (X : ExternalPerceptionBridges U J)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b, T.val.val.directMindObject h b ∧
      ∀ e t, e ≠ b → ImaginesAt U J h e t →
        ∃ o i, W.jointlyDeterminesEffect b e o ∧ T.val.val.occurrenceRepresentedBy i b o ∧
          T.val.val.perceivesOccurrenceIdea h i ∧ J.presentsAsHere h e i t := by
  obtain ⟨b,_,j,_,_,_,hp,rj,bd,_⟩ := II13 S T H B P F O D h g hum actual hg
  refine ⟨b,bd,?_⟩
  intro e t ne img
  obtain ⟨k,rk,links⟩ := X.b26PresentedThingLinksToIdeaOfThisBody h b e t j bd ne hp rj img
  exact X.b26CauseBelongsToBodilyAffectionHistory h b e t j bd rj ne
    ((II07 S T e b k j rk rj).mpr links) img

/-- The inadequacy applies to an idea carrying the appearance by
    way of the very affection selected in II.26, not to all possible
    avenues of knowledge of the same external thing. -/
theorem II26c (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (U : HumanBodyVocabulary W)
    (J : ImaginationVocabulary U) (X : ExternalPerceptionBridges U J)
    (L : InteractionLaws W) (C : AffectionContent W) (E : ExplanationScope T.val.val)
    (A : ExternalScopeBridges C E)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b, T.val.val.directMindObject h b ∧ ∀ e t, e ≠ b → ImaginesAt U J h e t →
      ∃ i, T.val.val.perceivesOccurrenceIdea h i ∧ J.presentsAsHere h e i t ∧
           ¬ AdequatelyExplains E i e := by
  obtain ⟨b,db,cover⟩ := II26 S T H B P F O D W U J X h g hum actual hg
  exact ⟨b,db,fun e t ne img => by
    obtain ⟨o,i,hit,repr,seen,here⟩ := cover e t ne img
    exact ⟨i,seen,here,(II25 S T F W L C E A b e o i hit repr).2⟩⟩

theorem II27 (F : FiniteIdeaBridges T.val.val) (W : BodyMotion T.val.val)
    (L : InteractionLaws W) (C : AffectionContent W) (E : ExplanationScope T.val.val)
    (A : OwnBodyScopeBridges C E)
    (b e : S.val.val.Thing) (o : S.val.val.Operation) (i : S.val.val.Idea)
    (effect : W.jointlyDeterminesEffect b e o) (repr : T.val.val.occurrenceRepresentedBy i b o) :
    C.ideaInvolvesBodyNature i b ∧ ¬ AdequatelyExplains E i b := by
  have partialEvidence := (II16 S T W L C b e o i effect repr).1
  obtain ⟨j,p,rj,finite,oper⟩ := A.b27BodyAsIndividualHasAlternativeCausalState b e o i effect repr
  let z : OperativeIdeaState T.val.val S.val.val.actualCase := ⟨(j,p),⟨b,rj,finite⟩,oper⟩
  obtain ⟨q,_,cause,_⟩ := II09OneStep S T F _ S.property.b13ActualCaseAdmissible z
  obtain ⟨c,needed,missing⟩ :=
    A.b27AlternativeBodyExplanationNotGivenInTheAffection b i j q partialEvidence rj cause
  exact ⟨partialEvidence,fun complete => missing (complete c needed)⟩

end Extended

/-- One affordance of one subject can be stable while the other
    affordances differ: knowing interaction x does not determine y. -/
theorem observedBodyDispositionCanLeaveAnotherUnfixed :
    ∃ one two : Bool → Bool, one false = two false ∧ one true ≠ two true :=
  ⟨fun _ => false,id,rfl,Bool.noConfusion⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II26c
#print axioms EthicaPartII.Extended.II27
