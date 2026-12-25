import Ethica.PartII.SharedReflectionModel

namespace EthicaPartII.Audit

open EthicaPartI.Audit

abbrev IdeaCoordinate := Sum Nat Nat
def taggedIdeatum : IdeaCoordinate → EthicaTarget Nat Bool
  | .inl x => .existence x
  | .inr x => .essence x

abbrev taggedBase : EthicaPartI := ideasWithTargets Bool IdeaCoordinate taggedIdeatum

abbrev taggedExtended : EthicaPartI.ExtendedModel :=
  targetIdeasExtended taggedIdeatum Sum.inl (fun _ => rfl)

def taggedEpisode : Vocabulary taggedBase where
  formsConcept m _ := m = (3 : Nat)
  conceptFollowsThinking m _ := m = (3 : Nat)
  mindActsInConcept m _ := m = (3 : Nat)
  seeminglyReceivesFromIdeatum _ _ := False
  genuineIntrinsicIdeaMark _ := True
  hasIntrinsicIdeaMark i mark :=
    i ≠ (Sum.inl 3 : IdeaCoordinate) ∨ mark ≠ (Sum.inr 99 : IdeaCoordinate)
  ideaHeldBy _ m := m = (3 : Nat) ∨ m = (1 : Nat)
  ideaMode := Sum.elim (· + 10) (· + 100)
  comprehensiveIdeaOf i g := i = (Sum.inl 0 : IdeaCoordinate) ∧ g = (0 : Nat)
  comprehensiveContent _ _ := True
  formalEssenceInAttribute _ a := a = (1 : Nat)
  objectiveIncludedIn i root := (∃ n : Nat, i = (Sum.inr n : IdeaCoordinate)) ∧
    root = (Sum.inl 0 : IdeaCoordinate)
  ideaRepresentsTemporalExistence i x := i = (Sum.inr x : IdeaCoordinate)
  ideaConnection i j := match (show IdeaCoordinate from i) with
    | .inl c => taggedBase.causes c (taggedBase.ideatum j)
    | .inr _ => False
  occurrenceRepresentedBy i x _ := i = (Sum.inl 3 : IdeaCoordinate) ∧ x = (4 : Nat)
  primaryIdeaFor i h := i = (Sum.inl 4 : IdeaCoordinate) ∧ h = (3 : Nat)
  divineIdeaQuaMind i h := (i = (Sum.inl 3 : IdeaCoordinate) ∨ i = (Sum.inl 13 : IdeaCoordinate) ∨ i = (Sum.inr 4 : IdeaCoordinate)) ∧ h = (3 : Nat)
  perceivesOccurrenceIdea h i := (i = (Sum.inl 3 : IdeaCoordinate) ∨ i = (Sum.inl 13 : IdeaCoordinate) ∨ i = (Sum.inr 4 : IdeaCoordinate)) ∧ h = (3 : Nat)
  humanComposedOf h x i := h = (3 : Nat) ∧ x = (4 : Nat) ∧ i = (Sum.inl 4 : IdeaCoordinate)
  IntrinsicCase := episodeII.IntrinsicCase
  intrinsicCaseAdmissible := episodeII.intrinsicCaseAdmissible
  intrinsicExists := episodeII.intrinsicExists
  intrinsicConceptAvailable := episodeII.intrinsicConceptAvailable
  extendsAttribute := episodeII.extendsAttribute
  human := episodeII.human
  mind := episodeII.mind
  thinks := episodeII.thinks
  timeNoLater l r := l = false ∨ r = true
  intrinsicNatureFixesDurationEnd := episodeII.intrinsicNatureFixesDurationEnd
  causesExistenceAlsoFixesDurationEnd := episodeII.causesExistenceAlsoFixesDurationEnd
  morePerfection := episodeII.morePerfection
  jointlyProduces := episodeII.jointlyProduces
  nonIdeaThoughtOf := episodeII.nonIdeaThoughtOf
  affectionOfMind := episodeII.affectionOfMind
  affectIdeatum := episodeII.affectIdeatum
  sensedAffection := episodeII.sensedAffection
  sensesOrPerceives := episodeII.sensesOrPerceives
  particularThought := episodeII.particularThought
  particularExtension := episodeII.particularExtension
  conceptInvolvesAttribute := episodeII.conceptInvolvesAttribute
  objectOccurrence := episodeII.objectOccurrence
  partOfInfiniteIntellect := episodeII.partOfInfiniteIntellect
  directMindObject := episodeII.directMindObject
  formalCauseAsAttribute := episodeII.formalCauseAsAttribute

theorem existenceTag (i : IdeaCoordinate) (n : Nat)
    (h : taggedIdeatum i = .existence n) : i = .inl n := by
  cases i with
  | inl m => exact congrArg Sum.inl (EthicaTarget.existence.inj h)
  | inr m => exact EthicaTarget.noConfusion h

theorem essenceTag (i : IdeaCoordinate) (n : Nat)
    (h : taggedIdeatum i = .essence n) : i = .inr n := by
  cases i with
  | inl m => exact EthicaTarget.noConfusion h
  | inr m => exact congrArg Sum.inr (EthicaTarget.essence.inj h)

theorem taggedCore : taggedEpisode.CoreLaws := by
  refine ⟨episodeIICore.d2,(fun _ _ h => h.1),(fun _ _ _ _ _ _ no => no),episodeIICore.d6,
    episodeIICore.a1,episodeIICore.a2,?_,episodeIICore.a4,episodeIICore.a5⟩
  refine ⟨(fun a h hit => ⟨(Sum.inl 0 : IdeaCoordinate),.inl hit.2,hit.1,rfl⟩),
    (Sum.inl 0 : IdeaCoordinate),(1 : Nat),.inr rfl,?_⟩
  intro a hit
  exact (by decide : (1 : Nat) ≠ 3) hit.2

theorem taggedBridges : BridgeAxioms taggedEpisode := by
  refine ⟨episodeIIBaseBridges.b01ThinkingHasAModalWitness,?_,?_,?_,?_,?_,?_,?_ ,
    ?_,episodeIIBaseBridges.b06AssignedAttributeCorrespondsToConcept,
    episodeIIBaseBridges.b06SelfConceivedAttributeExcludesOtherAttributeFromMode,
    episodeIIBaseBridges.b06AttributedModeHasFormalCauseQuaAttribute,
    episodeIIBaseBridges.b06AttributedCauseControlsAttributeOfConcept,?_,?_⟩
  · exact episodeIIBaseBridges.b01DifferentThoughtsShareAttribute
  · exact episodeIIBaseBridges.b02SensedBodyHasAModalWitness
  · exact episodeIIBaseBridges.b02DifferentExtendedModesShareAttribute
  · intro g _ hg _ _ _
    exact ⟨(Sum.inl 0 : IdeaCoordinate),⟨rfl,hg.1.1⟩,hg.1.1,
     ⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (10 : Nat) ≠ 0),rfl⟩⟩
  · intro _ _ _; exact ⟨(1 : Nat),rfl,trivial⟩
  · intro g i a hg _ _ _ _ x
    constructor
    · intro _
      classical
      by_cases xz : x = (0 : Nat)
      · exact .inl (xz.trans hg.1.1.symm)
      · exact .inr ⟨xz,hg.1.1,xz⟩
    · intro _; trivial
  · intro _ i j _ hi hj _
    exact hi.1.trans hj.1.symm
  · intro i _
    have nz : taggedEpisode.ideaMode i ≠ (0 : Nat) := by
      change IdeaCoordinate at i
      cases i with
      | inl n => change n + 10 ≠ 0; omega
      | inr n => change n + 100 ≠ 0; omega
    exact ⟨⟨(0 : Nat),⟨rfl,rfl⟩,nz,rfl⟩,nz⟩
  · intro c t i j ri rj h
    have eq := existenceTag i c ri
    subst i
    change taggedBase.causes c (taggedBase.ideatum j)
    exact rj.symm ▸ h
  · intro c t i j ri rj h
    have eq := existenceTag i c ri
    subst i
    change taggedBase.causes c (taggedBase.ideatum j) at h
    exact rj ▸ h

def taggedII : ExtendedModel taggedExtended := ⟨⟨taggedEpisode,taggedCore⟩,taggedBridges⟩

theorem taggedContainment : ContainmentBridges taggedEpisode := by
  constructor
  · intro g x hg
    exact ⟨fun _ => ⟨(1 : Nat),hg.1.1,rfl⟩,fun _ => .inl hg.1.1⟩
  · intro g x root i hg whole rr ri
    have root0 : root = (Sum.inl 0 : IdeaCoordinate) := whole.1
    subst root
    have idea := essenceTag i x ri
    subst i
    constructor
    · intro _; exact .inl rfl
    · intro _; exact ⟨⟨x,rfl⟩,rfl⟩
  · intro x i _ _ ri
    exact essenceTag i x ri

theorem bodyPartHasTaggedExistenceAndEssence :
    taggedBase.ideatum (Sum.inl 5 : IdeaCoordinate) = .existence (5 : Nat) ∧
    taggedBase.ideatum (Sum.inr 5 : IdeaCoordinate) = .essence (5 : Nat) ∧
    taggedEpisode.objectiveIncludedIn (Sum.inr 5 : IdeaCoordinate) (Sum.inl 0 : IdeaCoordinate) :=
  ⟨rfl,rfl,(Extended.II08Conditional taggedExtended taggedII taggedContainment
    (0 : Nat) (5 : Nat) (Sum.inl 0 : IdeaCoordinate) (Sum.inr 5 : IdeaCoordinate)
    (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩ rfl rfl).mp
      ⟨(1 : Nat),rfl,rfl⟩⟩


theorem taggedFinite (x : Nat) (hx : 3 ≤ x) : taggedBase.FiniteDeterminate x :=
  ⟨trivial,hx,(),x+1,Nat.succ_ne_self x,⟨hx,by omega⟩,hx,rfl⟩

theorem taggedFiniteIdeas : FiniteIdeaBridges taggedEpisode := by
  constructor
  · intro i hi
    obtain ⟨x,ri,fin⟩ := hi
    have eq := existenceTag i x ri
    subst i
    exact taggedFinite ((show Nat from x) + 10) (by omega)
  · intro w i o p hi _ acts
    obtain ⟨x,ri,fx⟩ := hi
    have eq := existenceTag i x ri
    subst i
    let a : Nat := x
    let c : Nat := p.val.1
    have hx : 3 ≤ a := fx.2.1
    have hp : 3 ≤ c := p.property.1.2.1
    change c = 0 ∨ (3 ≤ a+10 ∧ c = a+10+1) at acts
    have next : c = a+10+1 := by
      rcases acts with z | ⟨_,s⟩
      · omega
      · exact s
    exact ⟨(Sum.inl (a+1) : IdeaCoordinate),⟨a+1,rfl,taggedFinite _ (by omega)⟩,
      by change a+1+10 = c; omega⟩

theorem taggedActualDuration (x : Nat) : taggedEpisode.Duration x false false := by
  refine ⟨⟨.inl rfl,?_⟩,id⟩
  intro t _ beforeEnd
  change Bool at t
  cases t
  · exact .inr rfl
  · exact False.elim (beforeEnd.elim Bool.noConfusion Bool.noConfusion)

theorem taggedContainmentWithDuration (p : Nat)
    :
    taggedEpisode.objectiveIncludedIn (Sum.inr p : IdeaCoordinate) (Sum.inl 0 : IdeaCoordinate) ∧
    taggedEpisode.ideaRepresentsTemporalExistence (Sum.inr p : IdeaCoordinate) p :=
  let result := Extended.II08cConditional taggedExtended taggedII taggedContainment
     (0 : Nat) p (Sum.inl 0 : IdeaCoordinate) (Sum.inr p : IdeaCoordinate)
     (mixedGodAt (O := Bool)) ⟨rfl,rfl⟩ rfl rfl ⟨(1 : Nat),rfl,rfl⟩
  ⟨result.1,result.2 trivial ⟨false,false,taggedActualDuration p⟩⟩


theorem taggedBody : taggedEpisode.Body (4 : Nat) :=
  positiveIsBody 4 (by decide)

theorem taggedHumanEssence : HumanEssenceBridges taggedEpisode := by
  constructor
  · intro s ss _ w _
    have sz : (s : Nat) = (0 : Nat) := ss.1
    exact .inr (fun eq => (by decide : (0 : Nat) ≠ 3) (sz.symm.trans eq))
  · intro h _ existsH
    exact ⟨h,existsH,fun _ _ => ⟨id,fun no => no⟩⟩

theorem taggedMindConstitution : MindConstitutionBridges taggedEpisode := by
  constructor
  · intro h s g a hh _ _ _ _ _ _ _
    exact ⟨(Sum.inl 4 : IdeaCoordinate),⟨rfl,hh⟩,trivial⟩
  · intro h i hp hi
    exact ⟨(4 : Nat),congrArg taggedIdeatum hp.1,trivial⟩
  · intro h i x hh hp ri hx negative
    have x3 : (x : Nat) = (4 : Nat) := (Sum.inl.inj ((existenceTag i x ri).symm.trans hp.1))
    exact False.elim (negative (x3.symm ▸ taggedFinite 4 (by decide)))
  · intro h i x hp ri stable w hw
    have x3 : (x : Nat) = (4 : Nat) := (Sum.inl.inj ((existenceTag i x ri).symm.trans hp.1))
    obtain ⟨k,fin⟩ := (x3.symm ▸ taggedFinite 4 (by decide) : taggedBase.FiniteDeterminate x).2.2
    exact False.elim (stable.1 k fin)

theorem taggedOccurrences : ObjectOccurrenceBridges taggedEpisode := by
  constructor
  · intro g root x o j _ _ _ _ _ occ
    have hx : x = (4 : Nat) := occ
    subst x
    exact ⟨(Sum.inl 3 : IdeaCoordinate),⟨rfl,rfl⟩,⟨(3 : Nat),rfl,taggedFinite 3 (by decide)⟩,trivial⟩
  · intro x o i rep
    have hx : x = (4 : Nat) := rep.2
    have hi : i = (Sum.inl 3 : IdeaCoordinate) := rep.1
    subst x
    subst i
    exact ⟨(3 : Nat),rfl,.inr ⟨by decide,.inl rfl⟩⟩
  · intro x o i j p _ rep _ _ cause
    have hx : x = (4 : Nat) := rep.2
    have hi : i = (Sum.inl 3 : IdeaCoordinate) := rep.1
    subst x
    subst i
    change IdeaCoordinate at p
    cases p with
    | inl n =>
      change n+10 = 0 ∨ (13 ≥ 3 ∧ (n+10 = 14 ∨ (13 = 4 ∧ 6 ≤ n+10 ∧ n+10 ≤ 9))) at cause
      have p4 : n = 4 := by rcases cause with hc | ⟨_,hc | ⟨bad,_⟩⟩ <;> omega
      exact congrArg (fun z : Nat => (EthicaTarget.existence z : EthicaTarget Nat Bool)) p4
    | inr n =>
      change n+100 = 0 ∨ (13 ≥ 3 ∧ (n+100 = 14 ∨ (13 = 4 ∧ 6 ≤ n+100 ∧ n+100 ≤ 9))) at cause
      rcases cause with hc | ⟨_,hc | ⟨bad,_⟩⟩ <;> omega

theorem taggedMindPart : MindPartBridges taggedEpisode := by
  constructor
  · intro h i x hp _ _; exact hp.2
  · intro _ _ _; exact Iff.rfl
  · intro h x o i j p primary _ occur _ _ _
    exact ⟨.inl occur.1,primary.2⟩

theorem taggedMindBody : MindBodyBridges taggedEpisode := by
  constructor
  · intro h hh _
    refine ⟨(4 : Nat),(4 : Nat),(Sum.inl 4 : IdeaCoordinate),false,taggedBody,taggedFinite 4 (by decide),
      ⟨hh,rfl,.inl rfl⟩,rfl,rfl,?_⟩
    intro i rep
    exact ⟨.inl rep.1,hh⟩
  · intro h x b o i j hp rj ne repr _
    have hx : x = (4 : Nat) := Sum.inl.inj ((existenceTag j x rj).symm.trans hp.1)
    exact ne (hx.trans repr.2.symm)
  · intro h j x hp rj _
    exact ⟨hp.2,Sum.inl.inj ((existenceTag j x rj).symm.trans hp.1)⟩
  · intro h x dh
    exact ⟨(Sum.inl 4 : IdeaCoordinate),⟨rfl,dh.1⟩,congrArg (fun z : Nat => (EthicaTarget.existence z : EthicaTarget Nat Bool))
      dh.2.symm,dh.2.symm ▸ taggedFinite 4 (by decide)⟩
  · intro h b x y hh _ hb hx ne _
    exact False.elim (ne (hx.2.trans hb.2.symm))
  · intro h b i aff hh sense _ hp _
    exact ⟨hh,sense.2.1,hp.1⟩



theorem taggedPrimaryAndDistinctEssenceFamily :
    (∃ b aff j, taggedEpisode.Body b ∧ taggedBase.FiniteDeterminate b ∧
      taggedEpisode.sensedAffection (3 : Nat) b aff ∧ taggedEpisode.primaryIdeaFor j (3 : Nat) ∧
      taggedBase.ideatum j = .existence b ∧ taggedEpisode.directMindObject (3 : Nat) b ∧
      (∀ x, taggedEpisode.directMindObject (3 : Nat) x → x = b)) ∧
    ∀ p : Nat, taggedBase.ideatum (Sum.inl p : IdeaCoordinate) ≠ taggedBase.ideatum (Sum.inr p : IdeaCoordinate) :=
  ⟨Extended.II13 taggedExtended taggedII taggedHumanEssence taggedMindConstitution
    taggedMindPart taggedFiniteIdeas taggedOccurrences taggedMindBody (3 : Nat) (0 : Nat)
    rfl trivial (mixedGodAt (O := Bool)), fun _ e => EthicaTarget.noConfusion e⟩

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.bodyPartHasTaggedExistenceAndEssence
#print axioms EthicaPartII.Audit.taggedContainmentWithDuration
#print axioms EthicaPartII.Audit.taggedPrimaryAndDistinctEssenceFamily
