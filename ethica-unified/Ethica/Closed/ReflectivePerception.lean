import Ethica.Closed.ReflexiveThought
import Ethica.PartII.II24II25

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : EthicaClosed.ThroughIIConstitution)

/-- No fresh existential axiom for reflective tokens: represent the
actual formal mode and apply finite-idea transport to the result.
This concerns formal existence, not reflective access by a person. -/
theorem reflectionOfActualFiniteMode (g : F.M.Thing) (hg : F.M.God g) (i : F.M.Idea)
    (finite : F.M.FiniteDeterminate (F.N.ideaMode i)) :
    ∃ k, F.M.ideatum k = .existence (F.N.ideaMode i) ∧
      F.M.FiniteDeterminate (F.N.ideaMode k) ∧ F.M.InGod g (F.N.ideaMode k) := by
  obtain ⟨k,rk⟩ := F.toThroughII.representation.representsActual (F.N.ideaMode i) finite.1
  have kFinite := F.finiteIdeas.b09ActualSingularIdeaHasFiniteFormalMode k ⟨F.N.ideaMode i,rk,finite⟩
  let I := F.toThroughII.I
  obtain ⟨d,hd,actualD,situated,_⟩ := EthicaPartI.Extended.I15 I
  have ac := I.property.b13ActualCaseAdmissible
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 I
  have same := (unique d (actualD _ ac) hd.1).trans
    (unique g (EthicaPartI.Extended.I11GivenCandidate I g hg _ ac) hg.1).symm
  exact ⟨k,rk,kFinite,same ▸ (situated _ kFinite.1).1⟩

theorem reflectionSharesThoughtAttribute (g : F.M.Thing) (hg : F.M.God g)
    (i k : F.M.Idea) (liveI : F.M.Exists (F.N.ideaMode i)) (liveK : F.M.Exists (F.N.ideaMode k)) :
    ∃ a, F.M.thoughtAttribute a ∧
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode i) ∧
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode k) := by
  let I := F.toThroughII.I
  let T := F.toThroughII.II
  obtain ⟨a,ga,thought,all⟩ := Extended.II01 I T g hg
  have explained (r : F.M.Idea) (live : F.M.Exists (F.N.ideaMode r)) :
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode r) := by
    obtain ⟨mode,particular⟩ := T.property.b05ActualFormalIdeaIsAParticularThought r live
    exact F.toThroughII.explanation.realize g a _ mode
      ((Extended.II06 I T g (F.N.ideaMode r) a hg live mode ga (all _ particular)).1)
  exact ⟨a,thought,explained i liveI,explained k liveK⟩

/-- Actual reflective existence and scope come from different
places. The latter is the only metaperception field used here. -/
theorem II22 (R : ReflectionLayer F) (K : MetaperceptionBridges F.N R.links)
    (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b, F.N.directMindObject h b ∧ ∀ o, F.N.objectOccurrence b o →
      ∃ i k, F.N.occurrenceRepresentedBy i b o ∧ F.M.FiniteDeterminate (F.N.ideaMode i) ∧
        F.N.perceivesOccurrenceIdea h i ∧ F.M.ideatum k = .existence (F.N.ideaMode i) ∧
        F.M.FiniteDeterminate (F.N.ideaMode k) ∧ F.M.InGod g (F.N.ideaMode k) ∧
        F.N.divineIdeaQuaMind k h ∧ F.N.perceivesOccurrenceIdea h k ∧
        ∃ a, F.M.thoughtAttribute a ∧
          F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode i) ∧
          F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode k) := by
  obtain ⟨b,j,r,own,primary,tag,union,rr,_,_,reflected⟩ := F.II21 R h g human actual hg
  obtain ⟨_,_,_,finite⟩ := F.bodilyComposition.b13DirectObjectHasFiniteConstitutiveIdea h b own
  have scope := (Extended.II11c F.toThroughII.I F.toThroughII.II F.humanOrigin
    F.constitution F.partInIntellect h human actual).2
  refine ⟨b,own,?_⟩
  intro o occurs
  obtain ⟨i,rep,fi,_,qua,see⟩ :=
    F.II12ForPrimaryFinite h g b human actual hg j primary tag finite o occurs
  obtain ⟨k,rk,fk,inGod⟩ := F.reflectionOfActualFiniteMode g hg i fi
  have quaK := K.b22ReflectiveScopeIsSameSubject h b o j r i k own primary union rr reflected rep qua rk fk.1
  exact ⟨i,k,rep,fi,see,rk,fk,inGod,quaK,(scope k).mp quaK,
    F.reflectionSharesThoughtAttribute g hg i k fi.1 fk.1⟩

/-- Both directions of the restricted reading refer to the same
body. Mere phenomenal self-knowledge is not an adequate account
of self, and the converse requires a reflected act of perception. -/
theorem II23 (A : AffectionLayer F) (R : ReflectionLayer F)
    (K : MetaperceptionBridges F.N R.links)
    (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
    (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b, F.N.directMindObject h b ∧ ¬ S.directSelfKnowledge h ∧
      (S.knowsSelf h → ∃ o i, F.N.objectOccurrence b o ∧
        F.N.occurrenceRepresentedBy i b o ∧ F.N.perceivesOccurrenceIdea h i) ∧
      (∀ e o, A.motion.jointlyDeterminesEffect b e o → F.N.objectOccurrence b o → S.knowsSelf h) := by
  obtain ⟨b,_,_,own,_,_,_,notDirect,_⟩ := F.II19 A h g human actual hg
  obtain ⟨other,ownOther,meta⟩ := F.II22 R K h g human actual hg
  obtain ⟨w,_,_,_,_,_,_,unique,_⟩ := F.II13 h g human actual hg
  have same := (unique other ownOther).trans (unique b own).symm
  have notSelf : ¬ S.directSelfKnowledge h := fun direct => notDirect (S.b23AlignedDirectScope h b own direct)
  refine ⟨b,own,notSelf,fun knows =>
    (S.b23SelfKnowledgeIsDirectOrThroughBodilyAffection h b own knows).resolve_left notSelf,?_⟩
  intro e o joint occurs
  obtain ⟨i,k,rep,_,see,rk,_,_,_,seeK,_⟩ := meta o (same.symm ▸ occurs)
  have repB : F.N.occurrenceRepresentedBy i b o := same ▸ rep
  have inner := (Extended.II16 F.toThroughII.I F.toThroughII.II
    A.motion A.interaction A.content b e o i joint repB).1
  exact S.b23ReflectionOnBodilyAffectionCountsAsSelfKnowledge h b o i k own repB see inner rk seeK

/-- II.24: for each part, lack of a specified independent explanatory
factor in the same primary idea. Not absence of any other knowledge
the person might gain, nor monadic II.D4 inadequacy of that idea. -/
theorem II24 (A : AffectionLayer F) (E : ExplanationScope F.N)
    (P : PartScopeBridges A.humanBody E) (h g : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b j, F.N.directMindObject h b ∧ F.N.primaryIdeaFor j h ∧ F.M.ideatum j = .existence b ∧
      ∀ p, A.humanBody.bodyPartOf p b → ∃ c, E.requiredToExplain p c ∧ ¬ E.availableInIdea j c := by
  obtain ⟨b,j,body,_,primary,tag,own,_,_⟩ := F.II13 h g human actual hg
  obtain ⟨root,full,_,_⟩ := F.toThroughII.II03 g hg
  let I := F.toThroughII.I
  let T := F.toThroughII.II
  refine ⟨b,j,own,primary,tag,?_⟩
  intro p part
  obtain ⟨subpart,old,new,r,nested,past,gone,sameKind,sameUnion⟩ :=
    P.b24NestedPartCanLeaveWithoutChangeOfComponentForm b p body part
  have sameForm := Organization.lemma4RolePreservingReplacement P.componentKind old new ⟨sameKind,sameUnion⟩
  obtain ⟨i,o,ri,fi,oper⟩ := P.b24DivineIdeaOfPartHasFormalState g root b p hg full body part
  let z : OperativeIdeaState F.N F.M.actualCase := ⟨(i,o),⟨p,ri,fi⟩,oper⟩
  obtain ⟨q,_,cause,_⟩ := Extended.II09OneStep I T F.finiteIdeas _ I.property.b13ActualCaseAdmissible z
  obtain ⟨c,_,required,notAvailable⟩ :=
    P.b24IndependentHistoryNotAvailableFromWhole b p j subpart old new r i q part tag nested past gone sameForm ri cause
  exact ⟨c,required,notAvailable⟩

/-- II.25 for every represented instance, not merely one selected
idea. Involvement is verified but not confused with full explanation. -/
theorem II25ForAnyPercept (A : AffectionLayer F) (E : ExplanationScope F.N)
    (P : ExternalScopeBridges A.content E) (b e : F.M.Thing) (o : F.M.Operation)
    (i : F.M.Idea) (joint : A.motion.jointlyDeterminesEffect b e o)
    (rep : F.N.occurrenceRepresentedBy i b o) :
    A.content.ideaInvolvesBodyNature i e ∧
      (∃ c, E.requiredToExplain e c ∧ ¬ E.availableInIdea i c) ∧ ¬ AdequatelyExplains E i e := by
  have involves := (Extended.II16 F.toThroughII.I F.toThroughII.II
    A.motion A.interaction A.content b e o i joint rep).2
  obtain ⟨j,op,rj,finite,oper⟩ := P.b25ExternalBodyHasIndependentlyCausedIdea b e o i joint rep
  let z : OperativeIdeaState F.N F.M.actualCase := ⟨(j,op),⟨e,rj,finite⟩,oper⟩
  obtain ⟨q,_,edge,_⟩ := Extended.II09OneStep F.toThroughII.I F.toThroughII.II
    F.finiteIdeas _ F.toThroughII.I.property.b13ActualCaseAdmissible z
  obtain ⟨c,needed,missing⟩ := P.b25ExternalHistoryNotAvailableFromInteraction e i j q involves rj edge
  exact ⟨involves,⟨c,needed,missing⟩,fun all => missing (all c needed)⟩

/-- Exhibit the very same percept in an actual own-body episode.
The universal explanatory obstruction above supplies its scope. -/
theorem II25 (A : AffectionLayer F) (E : ExplanationScope F.N)
    (P : ExternalScopeBridges A.content E) (h g b e : F.M.Thing) (o : F.M.Operation)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (external : F.N.Body e) (joint : A.motion.jointlyDeterminesEffect b e o) :
    ∃ i, F.N.occurrenceRepresentedBy i b o ∧ F.M.Exists (F.N.ideaMode i) ∧
      F.N.perceivesOccurrenceIdea h i ∧ A.content.ideaInvolvesBodyNature i e ∧
      (∃ c, E.requiredToExplain e c ∧ ¬ E.availableInIdea i c) ∧ ¬ AdequatelyExplains E i e := by
  obtain ⟨i,rep,live,_,seen,_,_⟩ := F.II16Perceived A h g b e human actual hg own external o joint
  exact ⟨i,rep,live,seen,F.II25ForAnyPercept A E P b e o i joint rep⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.II22
#print axioms EthicaClosed.ThroughIIConstitution.II23
#print axioms EthicaClosed.ThroughIIConstitution.II24
#print axioms EthicaClosed.ThroughIIConstitution.II25
#print axioms EthicaClosed.ThroughIIConstitution.reflectionOfActualFiniteMode
#print axioms EthicaClosed.ThroughIIConstitution.II25ForAnyPercept
