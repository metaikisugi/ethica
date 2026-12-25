import Ethica.Closed.ConstitutivePerception
import Ethica.PartII.II19

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : EthicaClosed.ThroughIIConstitution)

structure AffectionLayer where
  motion : BodyMotion F.N
  humanBody : HumanBodyVocabulary motion
  interaction : InteractionLaws motion
  content : AffectionContent motion
  imagination : ImaginationVocabulary humanBody
  replay : ImaginationBridges humanBody imagination content
  postulates : SixBodyPostulates humanBody
  ownBodyKnowledge : BodyKnowledge humanBody content imagination

variable (A : AffectionLayer F)

/-- The same actual occurrence idea involves both bodies. An idea
merely associated with one of the bodies cannot replace the witness. -/
theorem II16Perceived (h g b e : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (hg : F.M.God g) (own : F.N.directMindObject h b) (external : F.N.Body e)
    (o : F.M.Operation) (joint : A.motion.jointlyDeterminesEffect b e o) :
    ∃ i, F.N.occurrenceRepresentedBy i b o ∧ F.M.Exists (F.N.ideaMode i) ∧
      F.N.divineIdeaQuaMind i h ∧ F.N.perceivesOccurrenceIdea h i ∧
      A.content.ideaInvolvesBodyNature i b ∧ A.content.ideaInvolvesBodyNature i e := by
  obtain ⟨u,_,body,_,_,_,_,only,perceives⟩ := F.II13 h g human actual hg
  have eq := only b own
  have bodyB : F.N.Body b := eq.symm ▸ body
  have occ := A.content.b16AffectionMakesBodilyOccurrence b e o bodyB external joint
  obtain ⟨i,rep,live,qua,see⟩ := perceives o (eq ▸ occ)
  have repB : F.N.occurrenceRepresentedBy i b o := eq.symm ▸ rep
  exact ⟨i,repB,live,qua,see,Extended.II16 F.toThroughII.I F.toThroughII.II
    A.motion A.interaction A.content b e o i joint repB⟩

/-- Number of distinct external bodies is not number of operations.
The postulate supplies the latter; this law selects a subfamily of
operations with genuinely distinct external contributors. -/
structure ExternalDiversity where
  distinctContributors :
    ∀ b, (∃ ops : Fin A.humanBody.minDiversity → F.M.Operation,
      (∀ a, ∃ e, F.N.Body e ∧ e ≠ b ∧ A.humanBody.externallyAffects e b (ops a)) ∧
      (∀ a c, ops a = ops c → a = c)) →
      ∃ (contributors : Fin A.humanBody.minDiversity → F.M.Thing)
        (acts : Fin A.humanBody.minDiversity → F.M.Operation),
        (∀ a, F.N.Body (contributors a) ∧ contributors a ≠ b ∧
          A.motion.jointlyDeterminesEffect b (contributors a) (acts a)) ∧
        (∀ a c, contributors a = contributors c → a = c)

theorem II16c1 (D : ExternalDiversity F A) (h g : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b, F.N.directMindObject h b ∧
      ∃ ext : Fin A.humanBody.minDiversity → F.M.Thing,
      (∀ a c, ext a = ext c → a = c) ∧ (∀ a, ext a ≠ b ∧ ∃ o i,
        F.N.occurrenceRepresentedBy i b o ∧ F.M.Exists (F.N.ideaMode i) ∧
        F.N.perceivesOccurrenceIdea h i ∧
        A.content.ideaInvolvesBodyNature i b ∧ A.content.ideaInvolvesBodyNature i (ext a)) := by
  obtain ⟨b,_,body,_,_,_,own,_,_⟩ := F.II13 h g human actual hg
  obtain ⟨ops,effects,noRepeat⟩ := A.postulates.post3ExternalReceptivityOfPartsAndWhole h b human own body b (.inl rfl)
  obtain ⟨ext,acts,hits,inject⟩ :=
    D.distinctContributors b ⟨ops,effects,fun _ _ p => noRepeat _ _ p⟩
  refine ⟨b,own,ext,inject,?_⟩
  intro a
  obtain ⟨eb,other,joint⟩ := hits a
  obtain ⟨i,rep,live,_,see,inner,outer⟩ :=
    F.II16Perceived A h g b (ext a) human actual hg own eb (acts a) joint
  exact ⟨other,acts a,i,rep,live,see,inner,outer⟩

/-- While a relevant bodily modification operates and nothing
excludes the object's presence, an actual idea presents it as here.
Presentation is not actual presence of the external object. -/
theorem II17 (h g b e : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (hg : F.M.God g) (own : F.N.directMindObject h b) (external : F.N.Body e) :
    ∀ o t, A.imagination.affectAt b e o t → ¬ A.imagination.blocksPresence h e t →
      ∃ i, F.N.occurrenceRepresentedBy i b o ∧ F.M.Exists (F.N.ideaMode i) ∧
        F.N.perceivesOccurrenceIdea h i ∧ A.imagination.presentsAsHere h e i t := by
  intro o t aff unblocked
  have joint := A.replay.b17OccurringAffectionUsesJointNature b e o t aff
  obtain ⟨i,rep,live,_,see,_,nature⟩ := F.II16Perceived A h g b e human actual hg own external o joint
  exact ⟨i,rep,live,see,A.replay.b17UnblockedInvolvingPerceptPresentsAsHere h b e o i t
    own aff unblocked see rep nature⟩

theorem II17cTrace (h g b e p q : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (hg : F.M.God g) (own : F.N.directMindObject h b) (external : F.N.Body e) (different : e ≠ b)
    (bp : A.humanBody.bodyPartOf p b) (bq : A.humanBody.bodyPartOf q b)
    (fluid : A.humanBody.fluidPart p) (soft : A.humanBody.softPart q)
    (impact : A.humanBody.repeatedlyDrivesPartInto e p q) (o₁ o₂ : F.M.Operation)
    (first : A.motion.impactAgainstImmovableBody p q o₁)
    (again : A.motion.impactAgainstImmovableBody p q o₂) :
    ∀ t, A.imagination.returnedFromTrace b e t → ¬ A.imagination.blocksPresence h e t →
      ¬ F.M.existsAtTime F.M.actualCase t e →
      (¬ F.M.existsAtTime F.M.actualCase t e) ∧ ImaginesAt A.humanBody A.imagination h e t := by
  obtain ⟨u,_,body,_,_,_,_,only,_⟩ := F.II13 h g human actual hg
  have bodyB : F.N.Body b := (only b own).symm ▸ body
  obtain ⟨surface,trace⟩ := A.postulates.post5RepeatedImpactChangesSurfaceAndImpressesTrace
    h b p q e human own bodyB bp bq fluid soft external different impact
  obtain ⟨r₁,a₁⟩ := A.interaction.ax2Reflection p q o₁ first
  obtain ⟨r₂,a₂⟩ := A.interaction.ax2Reflection p q o₂ again
  intro t replay unblocked absent
  obtain ⟨o,aff⟩ := A.replay.b17RepeatedSurfaceReplayRestoresTheSameKindOfAffection b p q e o₁ o₂ t
    surface trace replay r₁ a₁ r₂ a₂
  obtain ⟨i,_,_,seen,shown⟩ := F.II17 A h g b e human actual hg own external o t aff unblocked
  exact ⟨absent,i,seen,shown⟩

/-- A scoped reading: this is reproduction from the learned trace,
not every possible act of imagining the cue from another source. -/
theorem II18 (rules : AssociationBridges A.humanBody A.imagination)
    (h g b e : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (hg : F.M.God g) (own : F.N.directMindObject h b) (t : F.M.Time)
    (replaysCue : A.imagination.returnedFromTrace b e t) :
    ∀ d, F.N.Body d → d ≠ e → LearnedTogether A.humanBody A.imagination b e d →
      ¬ A.imagination.blocksPresence h d t → A.imagination.remembersAt h d t := by
  intro d body diff learned openD
  have ne : e ≠ d := Ne.symm diff
  obtain ⟨o,aff⟩ := rules.b18ReplayOfOneCuesOtherDisposition b e d t learned ne replaysCue
  obtain ⟨i,_,_,see,shown⟩ := F.II17 A h g b d human actual hg own body o t aff openD
  exact rules.b18AssociatedPresentationIsRecall h b e d t own learned ne replaysCue ⟨i,see,shown⟩

/-- Renewal, inherence in God, and perception by this finite mind
are three different claims. The restriction of the body's direct
idea is derived for the entire selected family of renewers. -/
theorem II19 (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (hg : F.M.God g) :
    ∃ b j, F.N.Body b ∧ F.N.directMindObject h b ∧ F.N.primaryIdeaFor j h ∧
      F.M.ideatum j = .existence b ∧ ¬ F.N.divineIdeaQuaMind j h ∧
      ¬ A.ownBodyKnowledge.directBodyKnowledge h b ∧
      (A.ownBodyKnowledge.knowsPresentOwnBody h b → ∃ i, A.ownBodyKnowledge.bodilyAffectionEvidence h b i) := by
  obtain ⟨b,j,body,_,primary,tag,own,_,_⟩ := F.II13 h g human actual hg
  obtain ⟨renewers,renew,_⟩ := A.postulates.post4NeedsManyRenewingBodies h b human own body
  have excluded (k : Fin A.humanBody.minDiversity) : ¬ F.N.divineIdeaQuaMind j h := by
    have source := (renew k).2.2
    obtain ⟨cause,i,ri⟩ := A.ownBodyKnowledge.b19RenewingBodyProvidesLinkedRepresentation b (renewers k) body source
    have related := (Extended.II07Tagged F.toThroughII.I F.toThroughII.II
      (renewers k) (.existence b) i j ri tag).mp cause
    exact A.ownBodyKnowledge.b19RenewalScopeNotMindAlone h b j (renewers k) i primary tag source ri related
  let k : Fin A.humanBody.minDiversity :=
    ⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 2) A.postulates.nontrivialDiversity⟩
  have specificExclusion := excluded k
  have noDirect : ¬ A.ownBodyKnowledge.directBodyKnowledge h b := fun know =>
    specificExclusion (((Extended.II11c F.toThroughII.I F.toThroughII.II F.humanOrigin
      F.constitution F.partInIntellect h human actual).2 j).mpr
      (A.ownBodyKnowledge.b19DirectKnowledgeRequiresConstitutivePercept h b j primary tag know))
  exact ⟨b,j,body,own,primary,tag,specificExclusion,noDirect,fun know =>
    (A.ownBodyKnowledge.b19ChannelsExhaustOwnBodyKnowledge h b human own know).resolve_left noDirect⟩

theorem II19ViaAffection (h g b e : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (hg : F.M.God g) (own : F.N.directMindObject h b) (external : F.N.Body e)
    (o : F.M.Operation) (t : F.M.Time) (aff : A.imagination.affectAt b e o t) :
    ∃ i, F.N.occurrenceRepresentedBy i b o ∧ F.M.Exists (F.N.ideaMode i) ∧
      A.ownBodyKnowledge.bodilyAffectionEvidence h b i ∧ A.ownBodyKnowledge.knowsPresentOwnBody h b := by
  obtain ⟨i,rep,live,_,seen,inner,_⟩ := F.II16Perceived A h g b e human actual hg own external o
    (A.replay.b17OccurringAffectionUsesJointNature b e o t aff)
  exact ⟨i,rep,live,A.ownBodyKnowledge.b19PerceivedAffectionRevealsPresentOwnBody h b e o i t
    own aff rep seen inner⟩

/-- Different bodily modifications do not alone count distinct
external subjects; here both modifications have the same source. -/
theorem manyOperationsMayHaveOnlyOneExternalContributor :
    ∃ affects : Bool → Bool → Prop, (∀ o, ∃ e, affects e o) ∧
      ¬ ∃ x y, x ≠ y ∧ (∃ o, affects x o) ∧ (∃ o, affects y o) :=
  ⟨fun e _ => e = true, fun _ => ⟨true,rfl⟩,
    fun ⟨_,_,different,⟨_,hx⟩,⟨_,hy⟩⟩ => different (hx.trans hy.symm)⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.II16Perceived
#print axioms EthicaClosed.ThroughIIConstitution.II16c1
#print axioms EthicaClosed.ThroughIIConstitution.II17
#print axioms EthicaClosed.ThroughIIConstitution.II17cTrace
#print axioms EthicaClosed.ThroughIIConstitution.II18
#print axioms EthicaClosed.ThroughIIConstitution.manyOperationsMayHaveOnlyOneExternalContributor
#print axioms EthicaClosed.ThroughIIConstitution.II19
#print axioms EthicaClosed.ThroughIIConstitution.II19ViaAffection
