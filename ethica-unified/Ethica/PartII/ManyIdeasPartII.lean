import Ethica.PartII.ManyIdeas

namespace EthicaPartII.Audit
open EthicaPartI.Audit

private def localNature (w : Bool) (x : Nat) : Prop := w = false ∨ x ≠ 3

def richII : Vocabulary manyIdeas where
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
  jointlyProduces members _ event := members = ([3,4] : List Nat) ∧ event = .operation (5 : Nat) ()
  nonIdeaThoughtOf a h := a = (4 : Nat) ∧ h = (3 : Nat)
  affectionOfMind a h := a = (4 : Nat) ∧ h = (3 : Nat)
  affectIdeatum a target := a = (4 : Nat) ∧ target = .existence (0 : Nat)
  ideaHeldBy _ m := m = (3 : Nat) ∨ m = (1 : Nat)
  sensedAffection h b a := h = (3 : Nat) ∧ b = (3 : Nat) ∧ (a = (4 : Nat) ∨ a = (5 : Nat))
  sensesOrPerceives h x := h = (3 : Nat) ∧ x = (3 : Nat)
  particularThought x := x ≠ (0 : Nat)
  particularExtension x := x = (3 : Nat)
  ideaMode i := Nat.succ i
  comprehensiveIdeaOf i g := i = (0 : Nat) ∧ g = (0 : Nat)
  comprehensiveContent _ _ := True
  conceptInvolvesAttribute _ a := a = (1 : Nat)
  formalEssenceInAttribute _ _ := False
  objectiveIncludedIn _ _ := False
  ideaRepresentsTemporalExistence _ _ := False
  ideaConnection i j := manyIdeas.causes i (.existence j)
  primaryIdeaFor i h := i = (3 : Nat) ∧ h = (3 : Nat)
  formalCauseAsAttribute g a _ := g = (0 : Nat) ∧ a = (1 : Nat)

private theorem richBody : richII.Body (3 : Nat) :=
  ⟨⟨(0 : Nat),⟨rfl,rfl⟩,(by decide : (3 : Nat) ≠ 0),rfl⟩,
    (0 : Nat),(1 : Nat),mixedGod,rfl,rfl,⟨(by decide : (3 : Nat) ≠ 0),rfl⟩,
      ⟨(by decide : (3 : Nat) ≠ 0),rfl⟩⟩

theorem richIICore : richII.CoreLaws := by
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
  · exact ⟨(3 : Nat),(3 : Nat),(4 : Nat),(5 : Nat),rfl,trivial,
      (by decide : (4 : Nat) ≠ 5),⟨rfl,rfl,.inl rfl⟩,⟨rfl,rfl,.inr rfl⟩⟩
  · intro _ x _ _ seen
    have hx : x = (3 : Nat) := seen.2
    exact .inl (hx.symm ▸ richBody)

private theorem richMode (x : Nat) (nz : x ≠ 0) : manyIdeas.Mode x :=
  ⟨(0 : Nat),⟨rfl,rfl⟩,nz,rfl⟩

private theorem richFinite (x : Nat) (hx : 3 ≤ x) : manyIdeas.FiniteDeterminate x :=
  ⟨trivial,hx,(),x+1,Nat.succ_ne_self x,⟨hx,by omega⟩,hx,rfl⟩

theorem richIIBaseBridges : BridgeAxioms richII := by
  constructor
  · intro _ _ _ _
    exact ⟨(1 : Nat),trivial,richMode 1 (by decide),(by decide : (1 : Nat) ≠ 0)⟩
  · intro a x thought assigned
    exact ⟨assigned.2,fun y hy => ⟨hy,assigned.2⟩⟩
  · intro h x a affect
    have x3 : x = (3 : Nat) := affect.2.1
    exact ⟨trivial,x3.symm ▸ richMode 3 (by decide),x3⟩
  · intro a x thought assigned
    exact ⟨assigned.2,fun y hy =>
      ⟨fun z => (by decide : (3 : Nat) ≠ 0) (hy.symm.trans z),assigned.2⟩⟩
  · intro g _ hg _ _ _
    exact ⟨(0 : Nat),⟨rfl,hg.1.1⟩,hg.1.1,richMode 1 (by decide)⟩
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
    exact ⟨richMode (Nat.succ i) (Nat.succ_ne_zero _), Nat.succ_ne_zero _⟩
  · intro _ _ h; exact h.2
  · intro _ a ha _ b different hb
    exact different (hb.trans ha.symm)
  · intro _ _ _ hg _ xa _; exact ⟨hg.1.1,xa.2⟩
  · intro _ _ _ h; exact h.2
  · intro c t i j ri rj dh
    have same : (i : Nat) = c := EthicaTarget.existence.inj ri
    have target : EthicaTarget.existence (j : Nat) = t := rj
    change manyIdeas.causes i (.existence j)
    rw [same,target]
    exact dh
  · intro c t i j ri rj dh
    have same : (i : Nat) = c := EthicaTarget.existence.inj ri
    have target : EthicaTarget.existence (j : Nat) = t := rj
    change manyIdeas.causes i (.existence j) at dh
    rw [same,target] at dh
    exact dh

def richIIExtended : ExtendedModel manyIdeasExtended := ⟨⟨richII,richIICore⟩,richIIBaseBridges⟩

theorem richIIFiniteIdeas : FiniteIdeaBridges richII := by
  constructor
  · intro i hi
    obtain ⟨x,ri,fin⟩ := hi
    let n : Nat := i
    let a : Nat := x
    have eq : n = a := EthicaTarget.existence.inj ri
    have hx : 3 ≤ a := fin.2.1
    exact richFinite (n+1) (by omega)
  · intro w i o p hi _ acts
    obtain ⟨x,ri,fx⟩ := hi
    let n : Nat := i
    let a : Nat := x
    let c : Nat := p.val.1
    have eq : n = a := EthicaTarget.existence.inj ri
    have hx : 3 ≤ a := fx.2.1
    have hp : 3 ≤ c := p.property.1.2.1
    change c = 0 ∨ (3 ≤ n+1 ∧ c = n+1+1) at acts
    have next : c = n+1+1 := by
      rcases acts with z | ⟨_,s⟩
      · omega
      · exact s
    exact ⟨n+1,⟨n+1,rfl,richFinite _ (by omega)⟩,next.symm⟩

theorem richIIFiniteChainConcrete :
    ∃ z : OperativeIdeaState richII manyIdeas.actualCase, z.val.1 = (3 : Nat) ∧
      ∃ seq : Nat → OperativeIdeaState richII manyIdeas.actualCase, seq 0 = z ∧
        ∀ n, FormalIdeaPredecessor richII manyIdeas.actualCase (seq (n+1)) (seq n) := by
  let z : OperativeIdeaState richII manyIdeas.actualCase :=
    ⟨((3 : Nat),()),⟨(3 : Nat),rfl,richFinite 3 (by decide)⟩,trivial⟩
  exact ⟨z,rfl,Extended.II09FormalModeChain manyIdeasExtended richIIExtended richIIFiniteIdeas
    _ manyIdeasBridges.b13ActualCaseAdmissible z⟩

theorem richIIHumanEssence : HumanEssenceBridges richII := by
  constructor
  · intro s ss _ w _
    have sz : (s : Nat) = (0 : Nat) := ss.1
    exact .inr (fun eq => (by decide : (0 : Nat) ≠ 3) (sz.symm.trans eq))
  · intro h _ existsH
    exact ⟨h,existsH,fun _ _ => ⟨id,fun no => no⟩⟩

theorem richIIMindConstitution : MindConstitutionBridges richII := by
  constructor
  · intro h s g a hh _ _ _ _ _ _ _
    exact ⟨(3 : Nat),⟨rfl,hh⟩,trivial⟩
  · intro h i hp hi
    exact ⟨i,rfl,trivial⟩
  · intro h i x hh hp ri hx negative
    have x3 : (x : Nat) = (3 : Nat) := (EthicaTarget.existence.inj ri).symm.trans hp.1
    exact False.elim (negative (x3.symm ▸ richFinite 3 (by decide)))
  · intro h i x hp ri stable w hw
    have x3 : (x : Nat) = (3 : Nat) := (EthicaTarget.existence.inj ri).symm.trans hp.1
    obtain ⟨k,fin⟩ := (x3.symm ▸ richFinite 3 (by decide) : manyIdeas.FiniteDeterminate x).2.2
    exact False.elim (stable.1 k fin)

theorem richII11HumanActualMind :
    ∃ i x, richII.primaryIdeaFor i (3 : Nat) ∧ manyIdeas.Exists (richII.ideaMode i) ∧
      manyIdeas.ideatum i = .existence x ∧ manyIdeas.FiniteDeterminate x :=
  Extended.II11 manyIdeasExtended richIIExtended richIIHumanEssence richIIMindConstitution _ rfl trivial

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.richIIFiniteChainConcrete
