import Ethica.Closed.FormalIdeas
import Ethica.PartII.II13
import Ethica.PartII.II15

namespace EthicaClosed
open EthicaPartII

structure ThroughIIConstitution extends ThroughII where
  humanOrigin : HumanEssenceBridges toThroughII.N
  constitution : MindConstitutionBridges toThroughII.N
  partInIntellect : MindPartBridges toThroughII.N
  finiteIdeas : FiniteIdeaBridges toThroughII.N
  occurrences : ObjectOccurrenceBridges toThroughII.N
  bodilyComposition : MindBodyBridges toThroughII.N

namespace ThroughIIConstitution
variable (F : ThroughIIConstitution)
abbrev M := F.toThroughII.M
abbrev N := F.toThroughII.N

/-- Knowledge qua the very same actual thing. The formal idea
actually exists; this is not an assertion that the occurrence is
eternal or exists in all possible cases. -/
theorem II09cFinite (g x : F.M.Thing) (hg : F.M.God g) (finite : F.M.FiniteDeterminate x)
    (o : F.M.Operation) (occurs : F.N.objectOccurrence x o)
    (j : F.M.Idea) (tag : F.M.ideatum j = .existence x) :
    ∃ i p, F.N.occurrenceRepresentedBy i x o ∧ F.M.FiniteDeterminate (F.N.ideaMode i) ∧
      F.M.InGod g (F.N.ideaMode i) ∧ F.N.ideaConnection j i ∧ F.M.ideatum p = .existence x ∧
      F.M.causes (F.N.ideaMode p) (.existence (F.N.ideaMode i)) := by
  obtain ⟨root,full,necessary,_⟩ := F.toThroughII.II03 g hg
  have ac := F.toThroughII.I.property.b13ActualCaseAdmissible
  obtain ⟨i,occ,singular,operative⟩ :=
    F.occurrences.b09cComprehensiveIdeaCoversFormallyOperatingOccurrence
      g root x o j hg full (necessary _ ac) tag finite occurs
  have iFinite := F.finiteIdeas.b09ActualSingularIdeaHasFiniteFormalMode i singular
  obtain ⟨y,ri,causal⟩ := F.occurrences.b09cOccurrenceHasCausalTarget x o i occ
  have connection := (EthicaPartII.Extended.II07Tagged F.toThroughII.I F.toThroughII.II
    x (.existence y) j i tag ri).mp causal
  let z : OperativeIdeaState F.N F.M.actualCase := ⟨(i,o),singular,operative⟩
  obtain ⟨p,_,cause,_⟩ := EthicaPartII.Extended.II09OneStep F.toThroughII.I F.toThroughII.II
    F.finiteIdeas _ ac z
  have identifies := F.occurrences.b09cCausalEdgeAndFormalPredecessorAlign x o i j p.val.1
    tag occ occurs connection cause
  obtain ⟨d,hd,actualD,situated,_⟩ := EthicaPartI.Extended.I15 F.toThroughII.I
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 F.toThroughII.I
  have actualG := EthicaPartI.Extended.I11GivenCandidate F.toThroughII.I g hg F.M.actualCase ac
  have same := (unique d (actualD _ ac) hd.1).trans (unique g actualG hg.1).symm
  exact ⟨i,p.val.1,occ,iFinite,same ▸ (situated _ iFinite.1).1,connection,identifies,cause⟩

/-- The occurrence part of II.9, forgetting finite determination
after the actual existence of its same witness has been established. -/
theorem II09c (g x : F.M.Thing) (hg : F.M.God g) (finite : F.M.FiniteDeterminate x)
    (o : F.M.Operation) (occurs : F.N.objectOccurrence x o)
    (j : F.M.Idea) (tag : F.M.ideatum j = .existence x) :
    ∃ i p, F.N.occurrenceRepresentedBy i x o ∧ F.M.Exists (F.N.ideaMode i) ∧
      F.M.InGod g (F.N.ideaMode i) ∧ F.N.ideaConnection j i ∧ F.M.ideatum p = .existence x ∧
      F.M.causes (F.N.ideaMode p) (.existence (F.N.ideaMode i)) := by
  obtain ⟨i,p,rep,fin,rest⟩ := F.II09cFinite g x hg finite o occurs j tag
  exact ⟨i,p,rep,fin.1,rest⟩

/-- Apply the very same mind's qualification to the occurrence
witness, without changing the chosen primary idea or body. -/
theorem II12ForPrimaryFinite (h g x : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (hg : F.M.God g) (j : F.M.Idea) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence x) (finite : F.M.FiniteDeterminate x)
    (o : F.M.Operation) (occurs : F.N.objectOccurrence x o) :
    ∃ i, F.N.occurrenceRepresentedBy i x o ∧ F.M.FiniteDeterminate (F.N.ideaMode i) ∧
      F.M.InGod g (F.N.ideaMode i) ∧ F.N.divineIdeaQuaMind i h ∧
      F.N.perceivesOccurrenceIdea h i := by
  obtain ⟨i,p,represented,real,present,edge,priorTag,causal⟩ := F.II09cFinite g x hg finite o occurs j tag
  have qua := F.partInIntellect.b12SameObjectPredecessorFixesMindQualification
    h x o i j p primary tag represented edge priorTag causal
  have part := EthicaPartII.Extended.II11c F.toThroughII.I F.toThroughII.II
    F.humanOrigin F.constitution F.partInIntellect h human actual
  exact ⟨i,represented,real,present,qua,(part.2 i).mp qua⟩

theorem II12ForPrimary (h g x : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (hg : F.M.God g) (j : F.M.Idea) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence x) (finite : F.M.FiniteDeterminate x)
    (o : F.M.Operation) (occurs : F.N.objectOccurrence x o) :
    ∃ i, F.N.occurrenceRepresentedBy i x o ∧ F.M.Exists (F.N.ideaMode i) ∧
      F.M.InGod g (F.N.ideaMode i) ∧ F.N.divineIdeaQuaMind i h ∧
      F.N.perceivesOccurrenceIdea h i := by
  obtain ⟨i,rep,fin,rest⟩ := F.II12ForPrimaryFinite h g x human actual hg j primary tag finite o occurs
  exact ⟨i,rep,fin.1,rest⟩

/-- Start with the actual finite constitutive object of II.11.
Each occurrence has a represented, actually existent idea perceived
by this same mind, not by another mind merely observing the body. -/
theorem II12 (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (hg : F.M.God g) :
    ∃ j x, F.N.primaryIdeaFor j h ∧ F.M.Exists (F.N.ideaMode j) ∧ F.M.ideatum j = .existence x ∧
      F.M.FiniteDeterminate x ∧ ∀ o, F.N.objectOccurrence x o →
        ∃ i, F.N.occurrenceRepresentedBy i x o ∧ F.M.Exists (F.N.ideaMode i) ∧
          F.M.InGod g (F.N.ideaMode i) ∧ F.N.divineIdeaQuaMind i h ∧ F.N.perceivesOccurrenceIdea h i := by
  obtain ⟨j,x,primary,real,tag,finite⟩ :=
    EthicaPartII.Extended.II11 F.toThroughII.I F.toThroughII.II F.humanOrigin F.constitution h human actual
  exact ⟨j,x,primary,real,tag,finite,
    fun o occurs => F.II12ForPrimary h g x human actual hg j primary tag finite o occurs⟩

/-- The reductio ruling out a distinct object uses the very same
II.12 perception proof. Existence is witnessed by the sensed body,
not deduced from uniqueness alone. -/
theorem II13 (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b j, F.N.Body b ∧ F.M.FiniteDeterminate b ∧ F.N.primaryIdeaFor j h ∧
      F.M.ideatum j = .existence b ∧ F.N.directMindObject h b ∧
      (∀ x, F.N.directMindObject h x → x = b) ∧
      (∀ o, F.N.objectOccurrence b o →
        ∃ i, F.N.occurrenceRepresentedBy i b o ∧ F.M.Exists (F.N.ideaMode i) ∧
          F.N.divineIdeaQuaMind i h ∧ F.N.perceivesOccurrenceIdea h i) := by
  obtain ⟨b,_,k,o,body,finite,_,rk,ho,perceives⟩ :=
    F.bodilyComposition.b13SensedBodySample h human actual
  obtain ⟨j,x,primary,_,rj,_⟩ := EthicaPartII.Extended.II11 F.toThroughII.I F.toThroughII.II
    F.humanOrigin F.constitution h human actual
  obtain ⟨i,_,rep,_,_,_,_,_⟩ := F.II09c g b hg finite o ho k rk
  have qua := ((EthicaPartII.Extended.II11c F.toThroughII.I F.toThroughII.II
    F.humanOrigin F.constitution F.partInIntellect h human actual).2 i).mpr (perceives i rep)
  have same : x = b := Classical.byContradiction (fun diff =>
    F.bodilyComposition.b13DifferentPrimaryObjectExcludesQuaMind
      h x b o i j primary rj diff rep qua)
  have tag : F.M.ideatum j = .existence b := same ▸ rj
  have db := F.bodilyComposition.b13ActualPrimaryTargetIsDirect h j b primary tag finite
  refine ⟨b,j,body,finite,primary,tag,db,?_,?_⟩
  · intro x dx
    apply Classical.byContradiction
    intro ne
    obtain ⟨k,hk,rk,hx⟩ := F.bodilyComposition.b13DirectObjectHasFiniteConstitutiveIdea h x dx
    obtain ⟨y,effect⟩ := EthicaPartI.Extended.I36 F.toThroughII.I x hx.1
    obtain ⟨o,occurs,sy,shows,noBody,noThought⟩ :=
      F.bodilyComposition.b13DistinctObjectHasPerceptuallyDisallowedEffect h b x y human body db dx ne effect
    obtain ⟨i,rep,_,_,_,perceived⟩ := F.II12ForPrimary h g x human actual hg k hk rk hx o occurs
    exact (F.toThroughII.II.val.property.a5 h y human sy (shows i rep perceived)).elim noBody noThought
  · intro o occurs
    obtain ⟨i,rep,existsIdea,_,qua,perceived⟩ := F.II12ForPrimary h g b human actual hg j primary tag finite o occurs
    exact ⟨i,rep,existsIdea,qua,perceived⟩

/-- The witnesses for composition are assigned together: distinct
bodily parts and their distinct existence-ideas. The proper-part
conclusion needs the stated mereological law, not just causation. -/
theorem II15 (K : ContainmentBridges F.N) (W : BodyMotion F.N) (U : HumanBodyVocabulary W)
    (L : SixBodyPostulates U) (C : IdeaCompositionBridges U)
    (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b j, F.N.Body b ∧ F.N.directMindObject h b ∧ F.N.primaryIdeaFor j h ∧ F.M.ideatum j = .existence b ∧
      ∃ (parts : Fin U.minDiversity → F.M.Thing) (ideas : Fin U.minDiversity → F.M.Idea),
        (∀ a, U.bodyPartOf (parts a) b ∧ F.M.ideatum (ideas a) = .existence (parts a) ∧
          C.ideaProperPartOf (ideas a) j) ∧
        (∀ a c, parts a = parts c → a = c) ∧ (∀ a c, ideas a = ideas c → a = c) := by
  obtain ⟨b,j,body,_,primary,rj,db,_,_⟩ := F.II13 h g human actual hg
  obtain ⟨root,full,_,_⟩ := F.toThroughII.II03 g hg
  have rg := C.b15RootRepresentsGodExistence g root hg full
  obtain ⟨parts,members,unique⟩ := (L.post1NestedDiverseParts h b human db body).1
  have witness (a : Fin U.minDiversity) :
      ∃ i, F.M.ideatum i = .existence (parts a) ∧ C.ideaProperPartOf i j := by
    have part := (members a).1
    obtain ⟨ne,existsP,duration,contained,e,i,re,ri⟩ :=
      C.b15PartsHaveDurationalAndEssentialWitnesses g b (parts a) hg body part
    obtain ⟨inRoot,temporal⟩ := EthicaPartII.Extended.II08cConditional F.toThroughII.I
      F.toThroughII.II K g (parts a) root e hg full rg re contained
    have edge := (EthicaPartII.Extended.II07Tagged F.toThroughII.I F.toThroughII.II
      (parts a) (.existence b) i j ri rj).mp (C.b15PartExertsConstitutiveCause b (parts a) body part existsP)
    exact ⟨i,ri,C.b15ContainmentAndConstitutiveOrderAreMereological b (parts a) root e i j
      part ne re ri rj inRoot (temporal existsP duration) edge⟩
  classical
  let ideas (a : Fin U.minDiversity) := Classical.choose (witness a)
  have named a := (Classical.choose_spec (witness a)).1
  refine ⟨b,j,body,db,primary,rj,parts,ideas,
    fun a => ⟨(members a).1,Classical.choose_spec (witness a)⟩,unique,?_⟩
  intro a c eq
  exact unique a c (EthicaTarget.existence.inj ((named a).symm.trans ((congrArg F.M.ideatum eq).trans (named c))))

end ThroughIIConstitution
end EthicaClosed
#print axioms EthicaClosed.ThroughIIConstitution.II09c
#print axioms EthicaClosed.ThroughIIConstitution.II12
#print axioms EthicaClosed.ThroughIIConstitution.II13
#print axioms EthicaClosed.ThroughIIConstitution.II15
