import Ethica.PartII.ManyIdeasPartII

namespace EthicaPartII.Audit
open EthicaPartI.Audit

abbrev perceptionBase : EthicaPartI := manyIdeasWithOperation Bool
abbrev perceptionBaseExtended : EthicaPartI.ExtendedModel := manyIdeasExtendedAt (O := Bool)

private def localNature (w : Bool) (x : Nat) : Prop := w = false ∨ x ≠ 3

def episodeII : Vocabulary perceptionBase where
  IntrinsicCase := Bool
  intrinsicCaseAdmissible _ := True
  intrinsicExists := localNature
  intrinsicConceptAvailable := localNature
  extendsAttribute a := a = (1 : Nat)
  human x := x = (3 : Nat)
  mind x := x = (3 : Nat)
  thinks x := x = (3 : Nat)
  formsConcept m _ := m = (3 : Nat)
  conceptFollowsThinking m _ := m = (3 : Nat)
  mindActsInConcept m _ := m = (3 : Nat)
  seeminglyReceivesFromIdeatum _ _ := False
  genuineIntrinsicIdeaMark _ := True
  hasIntrinsicIdeaMark _ _ := True
  timeNoLater _ _ := True
  intrinsicNatureFixesDurationEnd _ := False
  causesExistenceAlsoFixesDurationEnd _ _ := False
  morePerfection _ _ := False
  jointlyProduces members _ event := members = ([3,4] : List Nat) ∧ event = .operation (5 : Nat) false
  nonIdeaThoughtOf a h := a = (4 : Nat) ∧ h = (3 : Nat)
  affectionOfMind a h := a = (4 : Nat) ∧ h = (3 : Nat)
  affectIdeatum a target := a = (4 : Nat) ∧ target = .existence (0 : Nat)
  ideaHeldBy _ m := m = (3 : Nat) ∨ m = (1 : Nat)
  sensedAffection h b a := h = (3 : Nat) ∧ b = (4 : Nat) ∧ (a = (4 : Nat) ∨ a = (5 : Nat))
  sensesOrPerceives h x := h = (3 : Nat) ∧ x = (4 : Nat)
  particularThought x := x ≠ (0 : Nat)
  particularExtension x := x = (4 : Nat)
  ideaMode i := (show Nat from i) + 10
  comprehensiveIdeaOf i g := i = (0 : Nat) ∧ g = (0 : Nat)
  comprehensiveContent _ _ := True
  conceptInvolvesAttribute _ a := a = (1 : Nat)
  formalEssenceInAttribute _ _ := False
  objectiveIncludedIn _ _ := False
  ideaRepresentsTemporalExistence _ _ := False
  ideaConnection i j := perceptionBase.causes i (.existence j)
  primaryIdeaFor i h := i = (4 : Nat) ∧ h = (3 : Nat)
  objectOccurrence x _ := x = (4 : Nat)
  occurrenceRepresentedBy i x _ := i = (3 : Nat) ∧ x = (4 : Nat)
  partOfInfiniteIntellect h := h = (3 : Nat)
  divineIdeaQuaMind i h := (i = (3 : Nat) ∨ i = (13 : Nat)) ∧ h = (3 : Nat)
  perceivesOccurrenceIdea h i := (i = (3 : Nat) ∨ i = (13 : Nat)) ∧ h = (3 : Nat)
  directMindObject h x := h = (3 : Nat) ∧ x = (4 : Nat)
  humanComposedOf h x i := h = (3 : Nat) ∧ x = (4 : Nat) ∧ i = (4 : Nat)
  formalCauseAsAttribute g a _ := g = (0 : Nat) ∧ a = (1 : Nat)

private theorem episodeBody : episodeII.Body (4 : Nat) :=
  ⟨⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (4 : Nat) ≠ 0),rfl⟩,
    (0 : Nat),(1 : Nat),(mixedGodAt (O := Bool)),rfl,rfl,⟨(by decide : (4 : Nat) ≠ 0),rfl⟩,
      ⟨(by decide : (4 : Nat) ≠ 0),rfl⟩⟩

theorem episodeIICore : episodeII.CoreLaws := by
  classical
  constructor
  · intro x y
    constructor
    · intro setting w hw
      obtain ⟨present,absent⟩ := setting w hw
      have reverse (h : localNature w y) : localNature w x :=
        Classical.byContradiction (fun nx => absent nx h)
      exact ⟨⟨reverse,present⟩,⟨reverse,present⟩⟩
    · intro deps w hw
      have h := (deps w hw).1
      exact ⟨h.mpr,fun no yes => no (h.mp yes)⟩
  · intro _ _ h; exact h.1
  · intro _ _ _ _ _ _ no; exact no
  · intro _ _; exact Iff.rfl
  · intro x h
    have eq : x = (3 : Nat) := h
    subst x
    exact ⟨(by decide : (3 : Nat) ≠ 0), false,true,trivial,trivial,.inl rfl,
      (fun alt => alt.elim Bool.noConfusion (fun ne => ne rfl))⟩
  · intro _ h; exact h
  · refine ⟨(fun _ _ h => ⟨(0 : Nat),.inl h.2,h.1,rfl⟩),(0 : Nat),(1 : Nat),.inr rfl,?_⟩
    intro _ h
    exact (by decide : (1 : Nat) ≠ 3) h.2
  · exact ⟨(3 : Nat),(4 : Nat),(4 : Nat),(5 : Nat),rfl,trivial,
      (by decide : (4 : Nat) ≠ 5),⟨rfl,rfl,.inl rfl⟩,⟨rfl,rfl,.inr rfl⟩⟩
  · intro _ x _ _ seen
    have hx : x = (4 : Nat) := seen.2
    exact .inl (hx.symm ▸ episodeBody)

private theorem episodeMode (x : Nat) (nz : x ≠ 0) : perceptionBase.Mode x :=
  ⟨(0 : Nat),⟨rfl,rfl⟩,nz,rfl⟩

private theorem episodeFinite (x : Nat) (hx : 3 ≤ x) : perceptionBase.FiniteDeterminate x :=
  ⟨trivial,hx,(),x+1,Nat.succ_ne_self x,⟨hx,by omega⟩,hx,rfl⟩

theorem episodeIIBaseBridges : BridgeAxioms episodeII := by
  constructor
  · intro _ _ _ _
    exact ⟨(1 : Nat),trivial,episodeMode 1 (by decide),(by decide : (1 : Nat) ≠ 0)⟩
  · intro a x thought assigned
    exact ⟨assigned.2,fun y hy => ⟨hy,assigned.2⟩⟩
  · intro h x a affect
    have x3 : x = (4 : Nat) := affect.2.1
    exact ⟨trivial,x3.symm ▸ episodeMode 4 (by decide),x3⟩
  · intro a x thought assigned
    exact ⟨assigned.2,fun y hy =>
      ⟨fun z => (by decide : (4 : Nat) ≠ 0) (hy.symm.trans z),assigned.2⟩⟩
  · intro g _ hg _ _ _
    exact ⟨(0 : Nat),⟨rfl,hg.1.1⟩,hg.1.1,episodeMode 10 (by decide)⟩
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
    exact ⟨episodeMode ((show Nat from i) + 10) (by omega), by change (show Nat from i) + 10 ≠ 0; omega⟩
  · intro _ _ h; exact h.2
  · intro _ a ha _ b different hb
    exact different (hb.trans ha.symm)
  · intro _ _ _ hg _ xa _; exact ⟨hg.1.1,xa.2⟩
  · intro _ _ _ h; exact h.2
  · intro c t i j ri rj dh
    have same : (i : Nat) = c := EthicaTarget.existence.inj ri
    have target : EthicaTarget.existence (j : Nat) = t := rj
    change perceptionBase.causes i (.existence j)
    rw [same,target]
    exact dh
  · intro c t i j ri rj dh
    have same : (i : Nat) = c := EthicaTarget.existence.inj ri
    have target : EthicaTarget.existence (j : Nat) = t := rj
    change perceptionBase.causes i (.existence j) at dh
    rw [same,target] at dh
    exact dh

def episodeIIExtended : ExtendedModel perceptionBaseExtended := ⟨⟨episodeII,episodeIICore⟩,episodeIIBaseBridges⟩

theorem episodeIIFiniteIdeas : FiniteIdeaBridges episodeII := by
  constructor
  · intro i hi
    obtain ⟨x,ri,fin⟩ := hi
    let n : Nat := i
    let a : Nat := x
    have eq : n = a := EthicaTarget.existence.inj ri
    have hx : 3 ≤ a := fin.2.1
    exact episodeFinite (n+10) (by omega)
  · intro w i o p hi _ acts
    obtain ⟨x,ri,fx⟩ := hi
    let n : Nat := i
    let a : Nat := x
    let c : Nat := p.val.1
    have eq : n = a := EthicaTarget.existence.inj ri
    have hx : 3 ≤ a := fx.2.1
    have hp : 3 ≤ c := p.property.1.2.1
    change c = 0 ∨ (3 ≤ n+10 ∧ c = n+10+1) at acts
    have next : c = n+10+1 := by
      rcases acts with z | ⟨_,s⟩
      · omega
      · exact s
    exact ⟨n+1,⟨n+1,rfl,episodeFinite _ (by omega)⟩,by change n+1+10 = c; omega⟩

theorem episodeIIFiniteChainConcrete :
    ∃ z : OperativeIdeaState episodeII perceptionBase.actualCase, z.val.1 = (3 : Nat) ∧
      ∃ seq : Nat → OperativeIdeaState episodeII perceptionBase.actualCase, seq 0 = z ∧
        ∀ n, FormalIdeaPredecessor episodeII perceptionBase.actualCase (seq (n+1)) (seq n) := by
  let z : OperativeIdeaState episodeII perceptionBase.actualCase :=
    ⟨((3 : Nat),false),⟨(3 : Nat),rfl,episodeFinite 3 (by decide)⟩,trivial⟩
  exact ⟨z,rfl,Extended.II09FormalModeChain perceptionBaseExtended episodeIIExtended episodeIIFiniteIdeas
    _ (manyIdeasBridgesAt (O := Bool)).b13ActualCaseAdmissible z⟩

theorem episodeIIHumanEssence : HumanEssenceBridges episodeII := by
  constructor
  · intro s ss _ w _
    have sz : (s : Nat) = (0 : Nat) := ss.1
    exact .inr (fun eq => (by decide : (0 : Nat) ≠ 3) (sz.symm.trans eq))
  · intro h _ existsH
    exact ⟨h,existsH,fun _ _ => ⟨id,fun no => no⟩⟩

theorem episodeIIMindConstitution : MindConstitutionBridges episodeII := by
  constructor
  · intro h s g a hh _ _ _ _ _ _ _
    exact ⟨(4 : Nat),⟨rfl,hh⟩,trivial⟩
  · intro h i hp hi
    exact ⟨i,rfl,trivial⟩
  · intro h i x hh hp ri hx negative
    have x3 : (x : Nat) = (4 : Nat) := (EthicaTarget.existence.inj ri).symm.trans hp.1
    exact False.elim (negative (x3.symm ▸ episodeFinite 4 (by decide)))
  · intro h i x hp ri stable w hw
    have x3 : (x : Nat) = (4 : Nat) := (EthicaTarget.existence.inj ri).symm.trans hp.1
    obtain ⟨k,fin⟩ := (x3.symm ▸ episodeFinite 4 (by decide) : perceptionBase.FiniteDeterminate x).2.2
    exact False.elim (stable.1 k fin)

theorem episodeII11HumanActualMind :
    ∃ i x, episodeII.primaryIdeaFor i (3 : Nat) ∧ perceptionBase.Exists (episodeII.ideaMode i) ∧
      perceptionBase.ideatum i = .existence x ∧ perceptionBase.FiniteDeterminate x :=
  Extended.II11 perceptionBaseExtended episodeIIExtended episodeIIHumanEssence episodeIIMindConstitution _ rfl trivial

theorem oneOccurrenceBridges : ObjectOccurrenceBridges episodeII := by
  constructor
  · intro g root x o j _ _ _ _ _ occ
    have hx : x = (4 : Nat) := occ
    subst x
    exact ⟨(3 : Nat),⟨rfl,rfl⟩,⟨(3 : Nat),rfl,episodeFinite 3 (by decide)⟩,trivial⟩
  · intro x o i rep
    have hx : x = (4 : Nat) := rep.2
    have hi : i = (3 : Nat) := rep.1
    subst x
    subst i
    exact ⟨(3 : Nat),rfl,.inr ⟨by decide,.inl rfl⟩⟩
  · intro x o i j p _ rep _ _ cause
    have hx : x = (4 : Nat) := rep.2
    have hi : i = (3 : Nat) := rep.1
    subst x
    subst i
    let n : Nat := p
    change n+10 = 0 ∨ (13 ≥ 3 ∧ (n+10 = 14 ∨ (13 = 4 ∧ 6 ≤ n+10 ∧ n+10 ≤ 9))) at cause
    have p4 : n = 4 := by rcases cause with hc | ⟨_,hc | ⟨bad,_⟩⟩ <;> omega
    exact congrArg (fun z : Nat => (EthicaTarget.existence z : EthicaTarget Nat Bool)) p4

theorem oneMindPartBridges : MindPartBridges episodeII := by
  constructor
  · intro h i x hp _ _; exact hp.2
  · intro _ _ _; exact Iff.rfl
  · intro h x o i j p primary _ occur _ _ _
    exact ⟨.inl occur.1,primary.2⟩

theorem oneMindBodyBridges : MindBodyBridges episodeII := by
  constructor
  · intro h hh _
    refine ⟨(4 : Nat),(4 : Nat),(4 : Nat),false,episodeBody,episodeFinite 4 (by decide),
      ⟨hh,rfl,.inl rfl⟩,rfl,rfl,?_⟩
    intro i rep
    exact ⟨.inl rep.1,hh⟩
  · intro h x b o i j hp rj ne repr _
    have hx : x = (4 : Nat) := (EthicaTarget.existence.inj rj).symm.trans hp.1
    exact ne (hx.trans repr.2.symm)
  · intro h j x hp rj _
    exact ⟨hp.2,(EthicaTarget.existence.inj rj).symm.trans hp.1⟩
  · intro h x dh
    exact ⟨(4 : Nat),⟨rfl,dh.1⟩,congrArg (fun z : Nat => (EthicaTarget.existence z : EthicaTarget Nat Bool))
      dh.2.symm,dh.2.symm ▸ episodeFinite 4 (by decide)⟩
  · intro h b x y hh _ hb hx ne _
    exact False.elim (ne (hx.2.trans hb.2.symm))
  · intro h b i aff hh sense _ hp _
    exact ⟨hh,sense.2.1,hp.1⟩

theorem concreteBodilyOccurrenceIsPerceived :
    episodeII.directMindObject (3 : Nat) (4 : Nat) ∧ episodeII.objectOccurrence (4 : Nat) false ∧
    ∃ i, episodeII.occurrenceRepresentedBy i (4 : Nat) false ∧
      episodeII.perceivesOccurrenceIdea (3 : Nat) i := by
  have h := Extended.II12 perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
    episodeIIMindConstitution oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges
    (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  obtain ⟨j,x,hp,rx,_,each⟩ := h
  have same : x = (4 : Nat) := (EthicaTarget.existence.inj rx).symm.trans hp.1
  subst x
  exact ⟨⟨rfl,rfl⟩,rfl,each false rfl⟩

theorem concreteII13UniqueObject :
    ∃ b aff j, episodeII.Body b ∧ perceptionBase.FiniteDeterminate b ∧
      episodeII.sensedAffection (3 : Nat) b aff ∧ episodeII.primaryIdeaFor j (3 : Nat) ∧
      perceptionBase.ideatum j = .existence b ∧ episodeII.directMindObject (3 : Nat) b ∧
      (∀ x, episodeII.directMindObject (3 : Nat) x → x = b) :=
  Extended.II13 perceptionBaseExtended episodeIIExtended episodeIIHumanEssence episodeIIMindConstitution
    oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges oneMindBodyBridges
    (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))

/-- The Part I joint model and the early Part II perception model
    share two distinct operation indices with actual occurrences.
    Distinct operations need not have distinct representing ideas. -/
theorem concreteTwoBodilyOperationsArePerceived :
    ∃ o₁ o₂ : perceptionBase.Operation, o₁ ≠ o₂ ∧
      ∀ o, o = o₁ ∨ o = o₂ →
        episodeII.objectOccurrence (4 : Nat) o ∧
          ∃ i, episodeII.occurrenceRepresentedBy i (4 : Nat) o ∧
            episodeII.perceivesOccurrenceIdea (3 : Nat) i := by
  obtain ⟨j,x,hp,rx,_,each⟩ :=
    Extended.II12 perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
      episodeIIMindConstitution oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges
      (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have same : x = (4 : Nat) := (EthicaTarget.existence.inj rx).symm.trans hp.1
  subst x
  exact ⟨false,true,(by decide : false ≠ true),fun o _ => ⟨rfl,each o rfl⟩⟩

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.concreteBodilyOccurrenceIsPerceived
#print axioms EthicaPartII.Audit.concreteII13UniqueObject

#print axioms EthicaPartII.Audit.concreteTwoBodilyOperationsArePerceived
