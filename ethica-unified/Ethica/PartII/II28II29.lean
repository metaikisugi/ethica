import Ethica.PartII.II26II27

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M} {V : BodyMotion N}

structure ClarityVocabulary (E : ExplanationScope N) where
  clearAndDistinctQuaMind : M.Thing → M.Idea → Prop
  carriesConclusionAbout : M.Idea → M.Thing → Prop

def ConsequenceWithoutPremise (E : ExplanationScope N) (C : ClarityVocabulary E)
    (i : M.Idea) (x : M.Thing) : Prop :=
  C.carriesConclusionAbout i x ∧ ∃ r, E.requiredToExplain x r ∧ ¬ E.availableInIdea i r

theorem incompleteScopeHasMissingPremise (E : ExplanationScope N) (i : M.Idea) (x : M.Thing)
    (incomplete : ¬ AdequatelyExplains E i x) :
    ∃ r, E.requiredToExplain x r ∧ ¬ E.availableInIdea i r := by
  classical
  apply Classical.byContradiction
  intro none
  exact incomplete (fun r needed =>
    Classical.byContradiction (fun missing => none ⟨r,needed,missing⟩))

structure ConfusionBridges (U : HumanBodyVocabulary V)
    (C : AffectionContent V) (E : ExplanationScope N) (Q : ClarityVocabulary E) : Prop where
  b28BodyAndExternalInvolvementAreConclusions :
    ∀ i b e, C.ideaInvolvesBodyNature i b → C.ideaInvolvesBodyNature i e →
      Q.carriesConclusionAbout i b ∧ Q.carriesConclusionAbout i e
  b28ActualAffectionIncludesPartConclusions :
    ∀ h b e o i, N.human h → N.directMindObject h b →
      V.jointlyDeterminesEffect b e o → N.occurrenceRepresentedBy i b o →
      (AtLeast M.Operation U.minDiversity (fun p => ∃ c, N.Body c ∧ c ≠ b ∧ U.externallyAffects c b p)) →
      ∃ p, U.bodyPartOf p b ∧ Q.carriesConclusionAbout i p
  b28WholeIdeaBoundsAccessiblePartPremises :
    ∀ h b p j i o, N.primaryIdeaFor j h → M.ideatum j = .existence b →
      U.bodyPartOf p b → N.divineIdeaQuaMind i h → N.occurrenceRepresentedBy i b o →
      ∀ c, E.requiredToExplain p c → E.availableInIdea i c → E.availableInIdea j c
  b28ConclusionWithoutPremiseNotClear :
    ∀ h i x, N.divineIdeaQuaMind i h → ConsequenceWithoutPremise E Q i x →
      ¬ Q.clearAndDistinctQuaMind h i

structure ReflectiveAdequacyBridges (E : ExplanationScope N) : Prop where
  b29NecessaryBodyBasisAlsoRequiredReflectively :
    ∀ h b j i k c o, N.directMindObject h b → N.primaryIdeaFor j h →
      M.ideatum j = .existence b → M.ideatum k = .existence (N.ideaMode i) →
      N.occurrenceRepresentedBy i b o →
      E.requiredToExplain b c → E.requiredToExplain (N.ideaMode j) c
  b29ReflectingPreservesBodyBasisAccess :
    ∀ h b j i k c o, N.directMindObject h b → N.primaryIdeaFor j h →
      M.ideatum j = .existence b → M.ideatum k = .existence (N.ideaMode i) →
      N.occurrenceRepresentedBy i b o →
      E.requiredToExplain b c → E.availableInIdea k c → E.availableInIdea i c

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II28 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (U : HumanBodyVocabulary W) (Six : SixBodyPostulates U)
    (L : InteractionLaws W) (C : AffectionContent W) (E : ExplanationScope T.val.val)
    (A : PartScopeBridges U E) (X : ExternalScopeBridges C E)
    (Q : ClarityVocabulary E) (Z : ConfusionBridges U C E Q)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b, T.val.val.directMindObject h b ∧
      ∀ e o i, W.jointlyDeterminesEffect b e o → T.val.val.occurrenceRepresentedBy i b o →
      T.val.val.divineIdeaQuaMind i h →
      ConsequenceWithoutPremise E Q i e ∧
      (∃ p, U.bodyPartOf p b ∧ ConsequenceWithoutPremise E Q i p) ∧
      ¬ Q.clearAndDistinctQuaMind h i := by
  obtain ⟨b,_,_,body,_,_,_,_,db,unique⟩ := II13 S T H B P F O D h g hum actual hg
  obtain ⟨b',j,db',pr,rj,noParts⟩ := II24 S T H B P F O D W U E A h g hum actual hg
  have same : b' = b := unique b' db'
  subst b'
  refine ⟨b,db,?_⟩
  intro e o i joint repr qua
  obtain ⟨nb,ne⟩ := II16 S T W L C b e o i joint repr
  have ext : ConsequenceWithoutPremise E Q i e :=
    ⟨(Z.b28BodyAndExternalInvolvementAreConclusions i b e nb ne).2,
      incompleteScopeHasMissingPremise E i e (II25 S T F W L C E X b e o i joint repr).2⟩
  obtain ⟨p,part,concl⟩ := Z.b28ActualAffectionIncludesPartConclusions h b e o i hum db joint repr
    (Six.post3ExternalReceptivityOfPartsAndWhole h b hum db body b (.inl rfl))
  obtain ⟨c,needed,notAvailable⟩ := incompleteScopeHasMissingPremise E j p (noParts p part)
  have miss : ConsequenceWithoutPremise E Q i p :=
    ⟨concl,c,needed,fun has => notAvailable (Z.b28WholeIdeaBoundsAccessiblePartPremises h b p j i o
      pr rj part qua repr c needed has)⟩
  exact ⟨ext,⟨p,part,miss⟩,Z.b28ConclusionWithoutPremiseNotClear h i e qua ext⟩

theorem II29 (F : FiniteIdeaBridges T.val.val) (W : BodyMotion T.val.val)
    (L : InteractionLaws W) (C : AffectionContent W) (E : ExplanationScope T.val.val)
    (X : OwnBodyScopeBridges C E) (R : ReflectiveAdequacyBridges E)
    (h b e : S.val.val.Thing) (o : S.val.val.Operation) (i j k : S.val.val.Idea)
    (db : T.val.val.directMindObject h b) (primary : T.val.val.primaryIdeaFor j h)
    (rj : S.val.val.ideatum j = .existence b) (rk : S.val.val.ideatum k = .existence (T.val.val.ideaMode i))
    (joint : W.jointlyDeterminesEffect b e o) (repr : T.val.val.occurrenceRepresentedBy i b o) :
    ¬ AdequatelyExplains E k (T.val.val.ideaMode j) := by
  have lacks := (II27 S T F W L C E X b e o i joint repr).2
  intro complete
  apply lacks
  intro c needed
  exact R.b29ReflectingPreservesBodyBasisAccess h b j i k c o db primary rj rk repr needed
    (complete c (R.b29NecessaryBodyBasisAlsoRequiredReflectively h b j i k c o db primary rj rk repr needed))

/-- Episode-scoped corollary: ordinary exposure is only a name for the
    externally encountered, mind-relative affection in the premises.
    This is not closure under combining distinct pieces of information. -/
theorem II29cForEpisode
    (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (U : HumanBodyVocabulary W) (Six : SixBodyPostulates U)
    (L : InteractionLaws W) (C : AffectionContent W) (E : ExplanationScope T.val.val)
    (A : PartScopeBridges U E) (X : ExternalScopeBridges C E) (Y : OwnBodyScopeBridges C E)
    (R : ReflectiveAdequacyBridges E)
    (Q : ClarityVocabulary E) (Z : ConfusionBridges U C E Q)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b j, T.val.val.directMindObject h b ∧ T.val.val.primaryIdeaFor j h ∧
      ∀ e o i k, W.jointlyDeterminesEffect b e o → T.val.val.occurrenceRepresentedBy i b o →
        T.val.val.divineIdeaQuaMind i h →
        S.val.val.ideatum k = .existence (T.val.val.ideaMode i) →
        (¬ AdequatelyExplains E k (T.val.val.ideaMode j)) ∧
        (¬ AdequatelyExplains E i b) ∧ (¬ AdequatelyExplains E i e) ∧
        ¬ Q.clearAndDistinctQuaMind h i := by
  obtain ⟨b,_,j,_,_,_,primary,rj,db,unique⟩ := II13 S T H B P F O D h g hum actual hg
  obtain ⟨b',db',unclear⟩ := II28 S T H B P F O D W U Six L C E A X Q Z h g hum actual hg
  have eq := unique b' db'
  subst b'
  refine ⟨b,j,db,primary,?_⟩
  intro e o i k joint repr qua rk
  exact ⟨II29 S T F W L C E Y R h b e o i j k db primary rj rk joint repr,
    (II27 S T F W L C E Y b e o i joint repr).2,
    (II25 S T F W L C E X b e o i joint repr).2,(unclear e o i joint repr qua).2.2⟩

end Extended

/-- Even when two individual ideas are both missing a necessary premise,
    their combined information need not be incomplete. This is why the
    common-order corollary needs a global scope condition. -/
theorem separateIncompletenessDoesNotImplyJointIncompleteness :
    ∃ left right : Bool → Prop,
      ¬ left true ∧ ¬ right false ∧ (∀ x, left x ∨ right x) :=
  ⟨fun i => i = false,fun i => i = true,Bool.noConfusion,Bool.noConfusion,
    fun x => by cases x <;> first | exact .inl rfl | exact .inr rfl⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II28
#print axioms EthicaPartII.Extended.II29

#print axioms EthicaPartII.Extended.II29cForEpisode
