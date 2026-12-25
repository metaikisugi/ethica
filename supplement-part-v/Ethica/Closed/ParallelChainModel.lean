import Ethica.Closed.SameAttributeChain

namespace EthicaClosed.Audit
open EthicaPartI EthicaPartI.Audit EthicaPartII EthicaPartII.Audit

def parallelIdeaMode : IdeaCoordinate → Nat
  | .inl n => 4*n+203
  | .inr n => if n = 4 then 104 else if n = 6 then 106 else 4*n+201

theorem parallelIdeaModeInjective {i j : IdeaCoordinate}
    (h : parallelIdeaMode i = parallelIdeaMode j) : i = j := by
  cases i with
  | inl n =>
    cases j with
    | inl m => exact congrArg Sum.inl (by simp only [parallelIdeaMode] at h; omega)
    | inr m =>
      simp only [parallelIdeaMode] at h
      split at h
      · omega
      · split at h <;> omega
  | inr n =>
    cases j with
    | inl m =>
      simp only [parallelIdeaMode] at h
      split at h
      · omega
      · split at h <;> omega
    | inr m =>
      apply congrArg Sum.inr
      simp only [parallelIdeaMode] at h
      by_cases n4 : n = 4 <;> by_cases m4 : m = 4 <;>
        by_cases n6 : n = 6 <;> by_cases m6 : m = 6 <;>
        simp [n4,m4,n6,m6] at h <;> omega

theorem parallelModeIsThought (i : IdeaCoordinate) : chainAssigned (parallelIdeaMode i) 2 := by
  cases i with
  | inl n =>
    refine ⟨by simp [parallelIdeaMode],?_⟩
    unfold chainAttribute
    rw [if_neg]
    intro h
    change 4*n+203 = 4 ∨ (108 ≤ 4*n+203 ∧ (4*n+203) % 4 = 0) at h
    omega
  | inr n =>
    simp only [parallelIdeaMode]
    split
    · exact ⟨by decide,by decide⟩
    · split
      · exact ⟨by decide,by decide⟩
      · refine ⟨by omega,?_⟩
        unfold chainAttribute
        rw [if_neg]
        intro h
        unfold chainBodily at h
        omega

/-- Replace, not accumulate, the old finite existence and operation
edges that sent a thought to a different attribute. Keep the divine
root and use precisely the already-verified finite-sector recursion. -/
abbrev parallelBase : EthicaPartI := { chainBase with
  causes := fun (c : Nat) t => c = 0 ∨ chainExtraCause c t
  dependsForKnowledge := fun t (c : Nat) => c = 0 ∨ chainExtraCause c t
  includesInKnowledge := fun t (c : Nat) => c = 0 ∨ chainExtraCause c t
  determinesThis := fun (c x : Nat) _ => c = 0 ∨ (3 ≤ x ∧ c = chainNext x)
  externallyFixesExistence := fun (c x : Nat) => 3 ≤ x ∧ c = chainNext x
  externallyFixesOperation := fun (c x : Nat) => 3 ≤ x ∧ c = chainNext x }

def parallelCore : EthicaPartI.CoreModel := by
  let o := chainCore.property
  exact ⟨parallelBase,o.d1,o.d2Cross,o.d3,o.d5,o.a1,o.a2,
    ⟨fun _ _ _ _ => trivial,fun _ _ none _ => none ⟨(0 : Nat),.inl rfl,rfl⟩⟩,
    fun _ _ edge => ⟨edge,edge⟩,o.a5,o.a6,o.a7⟩

def parallelEpisode : EthicaPartII.Vocabulary parallelBase where
  formsConcept m _ := m = (3 : Nat)
  conceptFollowsThinking m _ := m = (3 : Nat)
  mindActsInConcept m _ := m = (3 : Nat)
  seeminglyReceivesFromIdeatum _ _ := False
  genuineIntrinsicIdeaMark _ := True
  hasIntrinsicIdeaMark i mark :=
    i ≠ (Sum.inl 3 : IdeaCoordinate) ∨ mark ≠ (Sum.inr 99 : IdeaCoordinate)
  ideaHeldBy _ m := m = (3 : Nat) ∨ m = (1 : Nat)
  ideaMode := parallelIdeaMode
  comprehensiveIdeaOf i g := i = (Sum.inl 0 : IdeaCoordinate) ∧ g = (0 : Nat)
  comprehensiveContent _ _ := True
  formalEssenceInAttribute _ a := a = (1 : Nat)
  objectiveIncludedIn i root := (∃ n : Nat, i = (Sum.inr n : IdeaCoordinate)) ∧
    root = (Sum.inl 0 : IdeaCoordinate)
  ideaRepresentsTemporalExistence i x := i = (Sum.inr x : IdeaCoordinate)
  ideaConnection i j := match (show IdeaCoordinate from i) with
    | .inl c => parallelBase.causes c (parallelBase.ideatum j)
    | .inr _ => False
  occurrenceRepresentedBy i x _ := i = (Sum.inl 3 : IdeaCoordinate) ∧ x = (4 : Nat)
  primaryIdeaFor i h := i = (Sum.inl 4 : IdeaCoordinate) ∧ h = (3 : Nat)
  divineIdeaQuaMind i h := (i = (Sum.inl 3 : IdeaCoordinate) ∨ i = (Sum.inl 13 : IdeaCoordinate) ∨ i = (Sum.inr 4 : IdeaCoordinate) ∨ i = (Sum.inr 6 : IdeaCoordinate)) ∧ h = (3 : Nat)
  perceivesOccurrenceIdea h i := (i = (Sum.inl 3 : IdeaCoordinate) ∨ i = (Sum.inl 13 : IdeaCoordinate) ∨ i = (Sum.inr 4 : IdeaCoordinate) ∨ i = (Sum.inr 6 : IdeaCoordinate)) ∧ h = (3 : Nat)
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
  particularThought (x : Nat) := chainAssigned x 2
  particularExtension := chainBodily
  conceptInvolvesAttribute := parallelBase.ofAttribute
  objectOccurrence := episodeII.objectOccurrence
  partOfInfiniteIntellect := episodeII.partOfInfiniteIntellect
  directMindObject := episodeII.directMindObject
  formalCauseAsAttribute g a target :=
    g = (0 : Nat) ∧ ∃ x, target = .existence x ∧ parallelBase.ofAttribute x a

theorem parallelI28At (w : parallelBase.Case) (s : parallelBase.FiniteOperativeState w) :
    ∃ run : Nat → parallelBase.FiniteOperativeState w,
      run 0 = s ∧ ∀ i,
        parallelBase.FiniteOperativePredecessor w (run (i+1)) (run i) ∧
        (show Nat from (run i).val.1) < (show Nat from (run (i+1)).val.1) ∧
        chainAttribute (run i).val.1 = chainAttribute s.val.1 := by
  let run : Nat → parallelBase.FiniteOperativeState w :=
    Nat.rec s (fun _ prior => chainStep w prior)
  refine ⟨run,rfl,?_⟩
  have invariant : ∀ i, chainAttribute (run i).val.1 = chainAttribute s.val.1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (chainAttributePreserved (run i).property.1.2.1).trans ih
  intro i
  have n : (3 : Nat) ≤ (show Nat from (run i).val.1) := (run i).property.1.2.1
  have lt := chainNextIncreases (run i).val.1
  exact ⟨⟨Nat.ne_of_gt lt,.inr ⟨n,rfl⟩,.inr ⟨n,rfl⟩⟩,lt,invariant i⟩

theorem parallelII05Local (g : Nat) (i : IdeaCoordinate) (hg : parallelBase.God g) :
    parallelBase.Mode (parallelEpisode.ideaMode i) ∧
    parallelEpisode.particularThought (parallelEpisode.ideaMode i) ∧
    parallelEpisode.formalCauseAsAttribute g (2 : Nat) (.existence (parallelEpisode.ideaMode i)) ∧
    ∀ a, parallelEpisode.formalCauseAsAttribute g a (.existence (parallelEpisode.ideaMode i)) → a = (2 : Nat) := by
  have own := parallelModeIsThought i
  have mode : parallelBase.Mode (parallelEpisode.ideaMode i) :=
    ⟨(0 : Nat),⟨rfl,rfl⟩,own.1,rfl⟩
  refine ⟨mode,own,⟨hg.1.1,_,rfl,own⟩,?_⟩
  rintro a ⟨_,x,h,ax⟩
  have eq := EthicaTarget.existence.inj h
  subst x
  exact ax.2.trans own.2.symm

theorem parallelII07Local (x : Nat) (j : IdeaCoordinate) :
    parallelEpisode.ideaConnection (Sum.inl x) j ↔ parallelBase.causes x (parallelBase.ideatum j) :=
  Iff.rfl

/-- A concrete body edge has a corresponding idea edge. The formal
thought predecessor need not be numerically that represented source's
mode: II.7 order and II.9 formal cause are separate predicates. -/
theorem parallelBodyAndIdeaOrder :
    parallelBase.causes (108 : Nat) (.existence (4 : Nat)) ∧
    parallelEpisode.ideaConnection (Sum.inl 108) (Sum.inl 4) ∧
    parallelBase.causes (223 : Nat) (.existence (219 : Nat)) ∧
    parallelEpisode.ideaMode (Sum.inl 108) = (635 : Nat) ∧
    ¬ parallelBase.causes (635 : Nat) (.existence (219 : Nat)) :=
  ⟨.inr ⟨by decide,rfl⟩,.inr ⟨by decide,rfl⟩,.inr ⟨by decide,rfl⟩,rfl,
    fun h => h.elim (by decide) (fun e => (by decide : (635 : Nat) ≠ 223) e.2)⟩

theorem parallelFiniteIdeaLaws : EthicaPartII.FiniteIdeaBridges parallelEpisode := by
  constructor
  · intro i actual
    obtain ⟨x,tag,fx⟩ := actual
    have tag' := existenceTag i x tag
    subst i
    exact chainFinite _ (by simp [parallelEpisode,parallelIdeaMode])
  · intro w i op p actual caused determined
    obtain ⟨x,tag,fx⟩ := actual
    have tag' := existenceTag i x tag
    subst i
    have xp : (3 : Nat) ≤ (show Nat from p.val.1) := p.property.1.2.1
    rcases caused with zero | prior
    · change (show Nat from p.val.1) = 0 at zero
      omega
    change Nat at x
    have h : (p.val.1 : Nat) = 4*(x+1)+203 := by
      have mode : (parallelEpisode.ideaMode (Sum.inl x) : Nat) = 4*x+203 := rfl
      have edge : (p.val.1 : Nat) = chainNext (parallelEpisode.ideaMode (Sum.inl x)) := prior.2
      have no4 : 4*x+203 ≠ 4 := by omega
      have no104 : 4*x+203 ≠ 104 := by omega
      calc
        _ = chainNext (parallelEpisode.ideaMode (Sum.inl x)) := edge
        _ = chainNext (4*x+203) := congrArg chainNext mode
        _ = 4*(x+1)+203 := by
          rw [chainNext,if_neg no4,if_neg no104]
          omega
    have hx : (3 : Nat) ≤ x := fx.2.1
    exact ⟨Sum.inl (x+1),⟨x+1,rfl,chainFinite _ (Nat.le_trans hx (Nat.le_succ x))⟩,h.symm⟩

def parallelDerivation : EthicaPartII.DerivationBridges parallelEpisode where
  followsInMind ps q h := ps = [(Sum.inr 4 : IdeaCoordinate)] ∧
    q = (Sum.inr 6 : IdeaCoordinate) ∧ h = (3 : Nat)
  followsQuaMind ps q h := ps = [(Sum.inr 4 : IdeaCoordinate)] ∧
    q = (Sum.inr 6 : IdeaCoordinate) ∧ h = (3 : Nat)
  b40ScopedDerivation _ _ _ d _ := d
  b40ConclusionRemainsInMind _ _ _ d := ⟨.inr (.inr (.inr d.2.1)),d.2.2⟩
  b40IntrinsicMarksPreserved _ _ _ d _ _ _ :=
    .inl (fun wrong => Sum.noConfusion (d.2.1.symm.trans wrong))

def parallelAffect : EthicaPartIII.Vocabulary parallelEpisode where
  causallyContributes h e := parallelBase.EffectFollowsFromNature h e ∨ e = Nat.succ (Nat.succ h)
  clearFromCauseAlone := parallelBase.EffectFollowsFromNature
  effectIn e h := e = Nat.succ (Nat.succ h)
  isBodilyModificationOf e b := (e : Nat) = Nat.succ b
  ideaOfModification i e := parallelBase.ideatum i = .existence e
  capacityAt x t := bif t then Nat.succ x else (x : Nat)
  supportsExercise e b := (e : Nat) = Nat.succ b
  impedesExercise _ _ := False
  bodilyChangeBetween _ l r := l ≠ r
  preservesTrace _ _ _ _ := False
  preservesImage _ _ _ _ := False

/-- A non-identity derivation between two adequacy-bearing essence
ideas in the actual mind, with an actual mental effect at the formal
conclusion mode and a passive effect kept distinct. This verifies
precursor constraints, not the full V.31 or V.42 bridges. -/
theorem parallelActualMindDerivesAnotherEssenceAndActs :
    parallelDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
    (Sum.inr 4 : IdeaCoordinate) ≠ Sum.inr 6 ∧
    parallelBase.ideatum (Sum.inr 6) = .essence (6 : Nat) ∧
    parallelEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) ∧
    parallelEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) ∧
    parallelEpisode.AdequateIdea (Sum.inr 4) ∧ parallelEpisode.AdequateIdea (Sum.inr 6) ∧
    parallelAffect.AdequateCause (3 : Nat) (parallelEpisode.ideaMode (Sum.inr 6)) ∧
    parallelAffect.Acts (3 : Nat) (parallelEpisode.ideaMode (Sum.inr 6)) ∧
    parallelAffect.Suffers (3 : Nat) (5 : Nat) := by
  have derive : parallelDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) :=
    ⟨rfl,rfl,rfl⟩
  have seen4 : parallelEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    ⟨.inr (.inr (.inl rfl)),rfl⟩
  have seen6 : parallelEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) :=
    ⟨.inr (.inr (.inr rfl)),rfl⟩
  have adequate4 : parallelEpisode.AdequateIdea (Sum.inr 4) :=
    fun _ _ => .inl (fun wrong => Sum.noConfusion wrong)
  have adequate6 : parallelEpisode.AdequateIdea (Sum.inr 6) :=
    fun _ _ => .inl (fun wrong => Sum.noConfusion wrong)
  have action : parallelBase.EffectFollowsFromNature (3 : Nat)
      (parallelEpisode.ideaMode (Sum.inr 6)) := .inr (.inr ⟨rfl,rfl⟩)
  have adequateCause : parallelAffect.AdequateCause (3 : Nat)
      (parallelEpisode.ideaMode (Sum.inr 6)) := ⟨.inl action,action⟩
  have passive : parallelAffect.Suffers (3 : Nat) (5 : Nat) := by
    refine ⟨.inl rfl,.inr rfl,?_⟩
    rintro (direct | finite)
    · exact (by decide : (3 : Nat) ≠ 0) direct.1
    · rcases finite with step | special
      · exact (by decide : (5 : Nat) ≠ 4) step.2
      · exact (by decide : (5 : Nat) ≠ 106) special.2
  exact ⟨derive,by decide,rfl,seen4,seen6,adequate4,adequate6,
    adequateCause,⟨action,adequateCause⟩,passive⟩

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.parallelCore
#print axioms EthicaClosed.Audit.parallelIdeaModeInjective
#print axioms EthicaClosed.Audit.parallelI28At
#print axioms EthicaClosed.Audit.parallelII05Local
#print axioms EthicaClosed.Audit.parallelBodyAndIdeaOrder
#print axioms EthicaClosed.Audit.parallelFiniteIdeaLaws

#print axioms EthicaClosed.Audit.parallelActualMindDerivesAnotherEssenceAndActs
