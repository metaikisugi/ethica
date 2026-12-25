import Ethica.Closed.ReflectivePerception
import Ethica.PartII.II28II29

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : EthicaClosed.ThroughIIConstitution)
variable (A : AffectionLayer F)

/-- A perceived external presence is a claim made in a given act,
not a proof that the object's physical existence holds at that time.
The source may be a previously lived bodily change. -/
structure DatedPresentationLaws where
  treatsAsActual : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Time → Prop
  sourceNotLater : F.M.Time → F.M.Time → Prop
  presentationMakesActualClaim :
    ∀ h e i t, F.N.perceivesOccurrenceIdea h i → A.imagination.presentsAsHere h e i t →
      treatsAsActual h e i t
  externalContentTouchesPrimaryIdea :
    ∀ h b e i j t, F.N.directMindObject h b → e ≠ b → F.N.primaryIdeaFor j h →
      F.M.ideatum j = .existence b → F.N.perceivesOccurrenceIdea h i → treatsAsActual h e i t →
      ∃ k, F.M.ideatum k = .existence e ∧ F.N.ideaConnection k j
  identifiesBodilyHistoryForSameIdea :
    ∀ h b e i t, F.N.directMindObject h b → e ≠ b → F.M.causes e (.existence b) →
      F.N.perceivesOccurrenceIdea h i → treatsAsActual h e i t →
      ∃ s o, sourceNotLater s t ∧ F.M.existsAtTime F.M.actualCase s e ∧
        A.imagination.affectAt b e o s ∧ F.N.occurrenceRepresentedBy i b o

/-- Necessity of the history of one's own bodily changes, organized
around the original II.7 contraposition; neither the percipient nor
their particular image is exchanged for a different witness. -/
theorem II26 (D : DatedPresentationLaws F A) (h g : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b, F.N.directMindObject h b ∧ ∀ e i t, e ≠ b →
      F.N.perceivesOccurrenceIdea h i → D.treatsAsActual h e i t →
      ∃ s o, D.sourceNotLater s t ∧ F.M.existsAtTime F.M.actualCase s e ∧
        A.imagination.affectAt b e o s ∧ F.N.occurrenceRepresentedBy i b o := by
  obtain ⟨b,j,_,_,primary,tag,own,_,_⟩ := F.II13 h g human actual hg
  refine ⟨b,own,?_⟩
  intro e i t different perceived claims
  obtain ⟨k,rk,connection⟩ :=
    D.externalContentTouchesPrimaryIdea h b e i j t own different primary tag perceived claims
  have causes := (Extended.II07Tagged F.toThroughII.I F.toThroughII.II e (.existence b) k j rk tag).mpr connection
  exact D.identifiesBodilyHistoryForSameIdea h b e i t own different causes perceived claims

/-- Apply II.25 to the very image used in this episode, even when the
external thing is absent now. The historic existence is not asserted
of the time at which it is imagined. -/
theorem II26c (D : DatedPresentationLaws F A) (E : ExplanationScope F.N)
    (P : ExternalScopeBridges A.content E) (h g : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b, F.N.directMindObject h b ∧ ∀ e i t, e ≠ b →
      F.N.perceivesOccurrenceIdea h i → A.imagination.presentsAsHere h e i t →
      (∃ c, E.requiredToExplain e c ∧ ¬ E.availableInIdea i c) ∧ ¬ AdequatelyExplains E i e := by
  obtain ⟨b,own,history⟩ := F.II26 A D h g human actual hg
  refine ⟨b,own,?_⟩
  intro e i t different sees presents
  obtain ⟨s,o,_,_,aff,rep⟩ :=
    history e i t different sees (D.presentationMakesActualClaim h e i t sees presents)
  have joint := A.replay.b17OccurringAffectionUsesJointNature b e o s aff
  exact (F.II25ForAnyPercept A E P b e o i joint rep).2

/-- II.27: the very same affection supplies one aspect of the
own body but not independent grounds for its other possible states. -/
theorem II27 (E : ExplanationScope F.N) (P : OwnBodyScopeBridges A.content E)
    (b e : F.M.Thing) (o : F.M.Operation) (i : F.M.Idea)
    (joint : A.motion.jointlyDeterminesEffect b e o) (rep : F.N.occurrenceRepresentedBy i b o) :
    A.content.ideaInvolvesBodyNature i b ∧
      (∃ c, E.requiredToExplain b c ∧ ¬ E.availableInIdea i c) ∧ ¬ AdequatelyExplains E i b := by
  have partialEvidence := (Extended.II16 F.toThroughII.I F.toThroughII.II
    A.motion A.interaction A.content b e o i joint rep).1
  obtain ⟨j,p,rj,finite,oper⟩ := P.b27BodyAsIndividualHasAlternativeCausalState b e o i joint rep
  let z : OperativeIdeaState F.N F.M.actualCase := ⟨(j,p),⟨b,rj,finite⟩,oper⟩
  obtain ⟨q,_,cause,_⟩ := Extended.II09OneStep F.toThroughII.I F.toThroughII.II F.finiteIdeas _
    F.toThroughII.I.property.b13ActualCaseAdmissible z
  obtain ⟨c,need,miss⟩ := P.b27AlternativeBodyExplanationNotGivenInTheAffection b i j q partialEvidence rj cause
  exact ⟨partialEvidence,⟨c,need,miss⟩,fun complete => miss (complete c need)⟩

theorem II28 (E : ExplanationScope F.N) (P : PartScopeBridges A.humanBody E)
    (X : ExternalScopeBridges A.content E) (Q : ClarityVocabulary E)
    (Z : ConfusionBridges A.humanBody A.content E Q) (h g : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b, F.N.directMindObject h b ∧
      ∀ e o i, A.motion.jointlyDeterminesEffect b e o → F.N.occurrenceRepresentedBy i b o →
      F.N.divineIdeaQuaMind i h →
      ConsequenceWithoutPremise E Q i e ∧
      (∃ p, A.humanBody.bodyPartOf p b ∧ ConsequenceWithoutPremise E Q i p) ∧
      ¬ Q.clearAndDistinctQuaMind h i := by
  obtain ⟨b,_,body,_,_,_,own,only,_⟩ := F.II13 h g human actual hg
  obtain ⟨d,j,ownD,primary,tag,missing⟩ := F.II24 A E P h g human actual hg
  have same := only d ownD
  subst d
  refine ⟨b,own,?_⟩
  intro e o i joint rep qua
  have inner := (Extended.II16 F.toThroughII.I F.toThroughII.II
    A.motion A.interaction A.content b e o i joint rep).1
  obtain ⟨outer,missExternal,_⟩ := F.II25ForAnyPercept A E X b e o i joint rep
  have ext : ConsequenceWithoutPremise E Q i e :=
    ⟨(Z.b28BodyAndExternalInvolvementAreConclusions i b e inner outer).2,missExternal⟩
  obtain ⟨p,part,conclusion⟩ := Z.b28ActualAffectionIncludesPartConclusions h b e o i human own joint rep
    (A.postulates.post3ExternalReceptivityOfPartsAndWhole h b human own body b (.inl rfl))
  obtain ⟨c,needed,absent⟩ := missing p part
  have missingInPerception : ConsequenceWithoutPremise E Q i p :=
    ⟨conclusion,c,needed,fun avail =>
      absent (Z.b28WholeIdeaBoundsAccessiblePartPremises h b p j i o primary tag part qua rep c needed avail)⟩
  exact ⟨ext,⟨p,part,missingInPerception⟩,Z.b28ConclusionWithoutPremiseNotClear h i e qua ext⟩

theorem II29 (E : ExplanationScope F.N) (Y : OwnBodyScopeBridges A.content E)
    (R : ReflectiveAdequacyBridges E) (h b e : F.M.Thing) (o : F.M.Operation) (i j k : F.M.Idea)
    (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence b) (rk : F.M.ideatum k = .existence (F.N.ideaMode i))
    (joint : A.motion.jointlyDeterminesEffect b e o) (rep : F.N.occurrenceRepresentedBy i b o) :
    ∃ c, E.requiredToExplain b c ∧ ¬ E.availableInIdea i c ∧
      E.requiredToExplain (F.N.ideaMode j) c ∧ ¬ E.availableInIdea k c := by
  obtain ⟨_,⟨c,needed,unavailable⟩,_⟩ := F.II27 A E Y b e o i joint rep
  have needs := R.b29NecessaryBodyBasisAlsoRequiredReflectively h b j i k c o own primary tag rk rep needed
  have misses : ¬ E.availableInIdea k c := fun avail =>
    unavailable (R.b29ReflectingPreservesBodyBasisAccess h b j i k c o own primary tag rk rep needed avail)
  exact ⟨c,needed,unavailable,needs,misses⟩

/-- Ordinary-order scope: a received external occurrence is being
considered in isolation, not compared with several independent
ideas and not enlarged by a later internal inference. -/
structure OrdinaryOrderScope where
  receivedEncounter : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  consideredAlone : F.M.Thing → F.M.Operation → Prop
  encounterOccurs :
    ∀ b e o, receivedEncounter b e o →
      A.motion.jointlyDeterminesEffect b e o ∧ F.N.objectOccurrence b o

/-- The same occurrence yields an actual first-order percept and a
reflection. The former lacks bodily explanations and the latter
lacks a basis for explaining the mind. Scope is one encounter only. -/
theorem II29c (M₀ : OrdinaryOrderScope F A) (E : ExplanationScope F.N)
    (P : PartScopeBridges A.humanBody E) (X : ExternalScopeBridges A.content E)
    (Y : OwnBodyScopeBridges A.content E) (Q : ClarityVocabulary E)
    (Z : ConfusionBridges A.humanBody A.content E Q)
    (R : ReflectiveAdequacyBridges E) (L : ReflectionLayer F) (K : MetaperceptionBridges F.N L.links)
    (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b j, F.N.directMindObject h b ∧ F.N.primaryIdeaFor j h ∧
      ∀ e o, M₀.receivedEncounter b e o → M₀.consideredAlone h o →
        ∃ i k, F.N.occurrenceRepresentedBy i b o ∧ F.N.perceivesOccurrenceIdea h i ∧
          F.M.ideatum k = .existence (F.N.ideaMode i) ∧ F.N.perceivesOccurrenceIdea h k ∧
          ¬ AdequatelyExplains E i e ∧ ¬ AdequatelyExplains E i b ∧
          ¬ AdequatelyExplains E k (F.N.ideaMode j) ∧ ¬ Q.clearAndDistinctQuaMind h i := by
  obtain ⟨b,j,_,_,primary,tag,own,only,_⟩ := F.II13 h g human actual hg
  obtain ⟨d,ownD,meta⟩ := F.II22 L K h g human actual hg
  have eqD := only d ownD
  subst d
  obtain ⟨f,ownF,notClear⟩ := F.II28 A E P X Q Z h g human actual hg
  have eqF := only f ownF
  subst f
  refine ⟨b,j,own,primary,?_⟩
  intro e o encounter _
  obtain ⟨joint,occ⟩ := M₀.encounterOccurs b e o encounter
  obtain ⟨i,k,rep,_,sees,rk,_,_,_,seesK,_⟩ := meta o occ
  have qua := ((Extended.II11c F.toThroughII.I F.toThroughII.II F.humanOrigin
    F.constitution F.partInIntellect h human actual).2 i).mpr sees
  obtain ⟨c,_,_,needed,unavailable⟩ := F.II29 A E Y R h b e o i j k own primary tag rk joint rep
  exact ⟨i,k,rep,sees,rk,seesK,(F.II25ForAnyPercept A E X b e o i joint rep).2.2,
    (F.II27 A E Y b e o i joint rep).2.2,fun all => unavailable (all c needed),
    (notClear e o i joint rep qua).2.2⟩

/-- A controlled counterexample: one historical encounter and today's
presentation do not entail physical co-presence today. -/
theorem historicalPresenceAndPresentImageNeedNotBeCurrentExistence :
    ∃ physical presented : Bool → Prop, physical false ∧ presented true ∧ ¬ physical true :=
  ⟨(· = false),(· = true),rfl,rfl,Bool.noConfusion⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.II26
#print axioms EthicaClosed.ThroughIIConstitution.II26c
#print axioms EthicaClosed.ThroughIIConstitution.II27
#print axioms EthicaClosed.ThroughIIConstitution.II28
#print axioms EthicaClosed.ThroughIIConstitution.II29
#print axioms EthicaClosed.ThroughIIConstitution.historicalPresenceAndPresentImageNeedNotBeCurrentExistence
#print axioms EthicaClosed.ThroughIIConstitution.II29c
