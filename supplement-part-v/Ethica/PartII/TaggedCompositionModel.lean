import Ethica.PartII.TaggedIdeaModel
import Ethica.PartII.II24II25

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def taggedMotion : BodyMotion taggedEpisode where
  motionAt := episodeMotion.motionAt
  admissibleTime := episodeMotion.admissibleTime
  simpleBody := episodeMotion.simpleBody
  isMotionRestOperation := episodeMotion.isMotionRestOperation
  operationAgreesWithState := episodeMotion.operationAgreesWithState
  jointlyDeterminesEffect := episodeMotion.jointlyDeterminesEffect
  participatesInEffectNature := episodeMotion.participatesInEffectNature
  impactAgainstImmovableBody := episodeMotion.impactAgainstImmovableBody
  equalityOfIncidentAndReflectedAngle := episodeMotion.equalityOfIncidentAndReflectedAngle
  reflectionContinuesMotion := episodeMotion.reflectionContinuesMotion

def taggedParts : HumanBodyVocabulary taggedMotion where
  minDiversity := episodeBodyParts.minDiversity
  bodyPartOf := episodeBodyParts.bodyPartOf
  intricatelyComposite := episodeBodyParts.intricatelyComposite
  partKind := episodeBodyParts.partKind
  fluidPart := episodeBodyParts.fluidPart
  softPart := episodeBodyParts.softPart
  hardPart := episodeBodyParts.hardPart
  externallyAffects := episodeBodyParts.externallyAffects
  disposesExternal := episodeBodyParts.disposesExternal
  movesExternal := episodeBodyParts.movesExternal
  continuouslyDependsForRenewal := episodeBodyParts.continuouslyDependsForRenewal
  repeatedlyDrivesPartInto := episodeBodyParts.repeatedlyDrivesPartInto
  surfaceChangesOnRepeatedImpact := episodeBodyParts.surfaceChangesOnRepeatedImpact
  impressesTraceOf := episodeBodyParts.impressesTraceOf


theorem taggedPostulates : SixBodyPostulates taggedParts :=
  ⟨episodeSixBodyPostulates.nontrivialDiversity,episodeSixBodyPostulates.post1NestedDiverseParts,
    episodeSixBodyPostulates.post2ThreeMaterialRoles,episodeSixBodyPostulates.post3ExternalReceptivityOfPartsAndWhole,
    episodeSixBodyPostulates.post4NeedsManyRenewingBodies,
    episodeSixBodyPostulates.post5RepeatedImpactChangesSurfaceAndImpressesTrace,
    episodeSixBodyPostulates.post6ExternalActivity⟩

/-- The last step of II.15 explicitly requires more than the
    existence of an order edge; the body parts identify those
    edges that are constitutive in the intended model. -/
def taggedComposition : IdeaCompositionBridges taggedParts where
  ideaProperPartOf i j :=
    ∃ p b, taggedParts.bodyPartOf p b ∧
      i = (Sum.inl p : IdeaCoordinate) ∧ j = (Sum.inl b : IdeaCoordinate) ∧
      taggedEpisode.ideaConnection i j ∧
      ∃ e root, taggedBase.ideatum e = .essence p ∧
        taggedEpisode.objectiveIncludedIn e root ∧ taggedEpisode.ideaRepresentsTemporalExistence e p
  b15RootRepresentsGodExistence := by
    intro g root hg full
    have rr : root = (Sum.inl 0 : IdeaCoordinate) := full.1
    have rg : g = (0 : Nat) := full.2
    subst g
    subst root
    rfl
  b15PartsHaveDurationalAndEssentialWitnesses := by
    intro g b p hg body part
    have hb : b = (4 : Nat) := part.1
    have choices : p = (5 : Nat) ∨ p = (6 : Nat) ∨ p = (7 : Nat) := part.2
    have diff : p ≠ b := by
      intro eq
      have bad : p = (4 : Nat) := eq.trans hb
      rcases choices with e | e | e
      · exact (by decide : (4 : Nat) ≠ 5) (bad.symm.trans e)
      · exact (by decide : (4 : Nat) ≠ 6) (bad.symm.trans e)
      · exact (by decide : (4 : Nat) ≠ 7) (bad.symm.trans e)
    exact ⟨diff,trivial,⟨false,false,taggedActualDuration p⟩,
      ⟨(1 : Nat),hg.1.1,rfl⟩,(Sum.inr p : IdeaCoordinate),(Sum.inl p : IdeaCoordinate),rfl,rfl⟩
  b15PartExertsConstitutiveCause := by
    intro b p _ part _
    have hdr : b = (4 : Nat) := part.1
    subst b
    have choices : p = (5 : Nat) ∨ p = (6 : Nat) ∨ p = (7 : Nat) := part.2
    rcases choices with e | e | e
    · subst p; exact .inr ⟨by decide,.inl rfl⟩
    · subst p; exact .inr ⟨by decide,.inr ⟨rfl,by decide,by decide⟩⟩
    · subst p; exact .inr ⟨by decide,.inr ⟨rfl,by decide,by decide⟩⟩
  b15ContainmentAndConstitutiveOrderAreMereological := by
    intro b p root e i j part ne re ri rj included temporal ordered
    exact ⟨p,b,part,existenceTag i p ri,existenceTag j b rj,ordered,e,root,re,included,temporal⟩

theorem taggedActualBodyIdeaIsComposite :
    AtLeast taggedBase.Idea 2
      (fun i => taggedComposition.ideaProperPartOf i (Sum.inl 4 : IdeaCoordinate)) := by
  obtain ⟨b,j,body,primary,rj,parts⟩ :=
    Extended.II15 taggedExtended taggedII taggedHumanEssence taggedMindConstitution
      taggedMindPart taggedFiniteIdeas taggedOccurrences taggedMindBody taggedContainment
      taggedMotion taggedParts taggedPostulates taggedComposition
      (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have pj : j = (Sum.inl 4 : IdeaCoordinate) := primary.1
  subst j
  exact parts


def taggedIndependentHistory : ExplanationScope taggedEpisode where
  requiredToExplain p c := c = (show Nat from p) + 1 ∨ (p = (14 : Nat) ∧ c = (5 : Nat))
  availableInIdea i c := (i ≠ (Sum.inl 4 : IdeaCoordinate) ∧ i ≠ (Sum.inl 3 : IdeaCoordinate) ∧ i ≠ (Sum.inl 13 : IdeaCoordinate)) ∨ c = (4 : Nat)

private def componentOrganization (p : Nat) (replacement : Bool) :
    BodyOrganization taggedBase Bool where
  occupant r := if r then p+102 else if replacement then p+101 else p+100
  adjacent r s := !(r == s)
  rate _ := 1
  ratePositive _ := by decide

def taggedComponentHistory : PartScopeBridges taggedParts taggedIndependentHistory where
  Role := Bool
  componentKind _ := 0
  nestedPartOf q p := q = (show Nat from p) + 100
  b24NestedPartCanLeaveWithoutChangeOfComponentForm := by
    intro b p _ _
    let x : Nat := p
    refine ⟨x+100,componentOrganization x false,componentOrganization x true,false,
      rfl,rfl,?_,(fun _ => rfl),⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
    change x+101 ≠ x+100
    omega
  b24DivineIdeaOfPartHasFormalState := by
    intro g root b p hg whole body part
    let x : Nat := p
    have choices : x = 5 ∨ x = 6 ∨ x = 7 := part.2
    have lower : 3 ≤ x := by rcases choices with a | a | a <;> omega
    exact ⟨(Sum.inl x : IdeaCoordinate),false,rfl,taggedFinite x lower,trivial⟩
  b24IndependentHistoryNotAvailableFromWhole := by
    intro b p j sub old new r i q part rj nested eqPast neNew same ri cause
    let x : Nat := p
    have choices : x = 5 ∨ x = 6 ∨ x = 7 := part.2
    have lower : 3 ≤ x := by rcases choices with a | a | a <;> omega
    have b4 : b = (4 : Nat) := part.1
    subst b
    have j4 := existenceTag j 4 rj
    subst j
    have ip := existenceTag i p ri
    subst i
    obtain ⟨y,ry,_⟩ := q.property.1
    have ty := existenceTag q.val.1 y ry
    let n : Nat := y
    have fx : taggedEpisode.ideaMode q.val.1 = n+10 := by rw [ty]; rfl
    have cc : taggedBase.causes (n+10) (.existence (x+10)) := fx ▸ cause
    change n+10 = 0 ∨ (3 ≤ x+10 ∧ (n+10 = x+10+1 ∨ (x+10 = 4 ∧ 6 ≤ n+10 ∧ n+10 ≤ 9))) at cc
    have step : n = x+1 := by rcases cc with z | ⟨_,ss | ⟨bad,_⟩⟩ <;> omega
    exact ⟨y,ry,.inl step,fun a => a.elim (fun ne => ne.1 rfl) (fun bad => by
      have h : n = 4 := bad
      rcases choices with h1 | h1 | h1 <;> omega)⟩

theorem theSamePartIsRepresentedButNotAdequatelyExplained :
    taggedComposition.ideaProperPartOf (Sum.inl 6 : IdeaCoordinate) (Sum.inl 4 : IdeaCoordinate) ∧
    ¬ AdequatelyExplains taggedIndependentHistory (Sum.inl 4 : IdeaCoordinate) (6 : Nat) := by
  have part : taggedParts.bodyPartOf (6 : Nat) (4 : Nat) := ⟨rfl,.inr (.inl rfl)⟩
  have rel := taggedContainmentWithDuration 6
  have order := (Extended.II07 taggedExtended taggedII (6 : Nat) (4 : Nat)
    (Sum.inl 6 : IdeaCoordinate) (Sum.inl 4 : IdeaCoordinate) rfl rfl).mp
      (taggedComposition.b15PartExertsConstitutiveCause _ _ taggedBody part trivial)
  have component := taggedComposition.b15ContainmentAndConstitutiveOrderAreMereological
    (4 : Nat) (6 : Nat) (Sum.inl 0 : IdeaCoordinate) (Sum.inr 6 : IdeaCoordinate)
    (Sum.inl 6 : IdeaCoordinate) (Sum.inl 4 : IdeaCoordinate)
    part (by decide : (6 : Nat) ≠ 4) rfl rfl rfl rel.1 rel.2 order
  obtain ⟨b,j,db,hp,rj,each⟩ :=
    Extended.II24 taggedExtended taggedII taggedHumanEssence taggedMindConstitution
      taggedMindPart taggedFiniteIdeas taggedOccurrences taggedMindBody taggedMotion taggedParts
      taggedIndependentHistory taggedComponentHistory (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have hb : b = (4 : Nat) := db.2
  have hj : j = (Sum.inl 4 : IdeaCoordinate) := hp.1
  subst b
  subst j
  exact ⟨component,each _ part⟩


/-- A stable role/interaction view can recover communication without
    recovering a changing independent history. The distinction only
    follows when the forgotten coordinate really can vary in that view. -/
theorem samePartRoleDoesNotDetermineIndependentHistory :
    ∃ view : Bool → Nat × Nat,
      (∀ w, (view w).2 = 1) ∧ ¬ ∃ recover : Nat × Nat → Bool, ∀ w, recover (view w) = w := by
  refine ⟨fun _ => (6,1),fun _ => rfl,?_⟩
  rintro ⟨recover,all⟩
  exact Bool.noConfusion ((all false).symm.trans (all true))

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.taggedActualBodyIdeaIsComposite
#print axioms EthicaPartII.Audit.theSamePartIsRepresentedButNotAdequatelyExplained
#print axioms EthicaPartII.Audit.samePartRoleDoesNotDetermineIndependentHistory
