import Ethica.Closed.ParallelOccurrenceAudit

namespace EthicaClosed.Audit
open EthicaPartI EthicaPartII EthicaPartII.Audit

/-- Move the existence-idea labels, not the represented targets. The
three affected targets remain finite. -/
def occurrencePerm (x : Nat) : Nat :=
  if x = 4 then 5 else if x = 5 then 8 else if x = 8 then 4 else x

def occurrenceInv (x : Nat) : Nat :=
  if x = 5 then 4 else if x = 8 then 5 else if x = 4 then 8 else x

private theorem occurrenceInverse (x : Nat) : occurrenceInv (occurrencePerm x) = x := by
  by_cases h4 : x = 4 <;> by_cases h5 : x = 5 <;> by_cases h8 : x = 8 <;>
    simp_all [occurrencePerm, occurrenceInv]

private theorem occurrenceInverse' (x : Nat) : occurrencePerm (occurrenceInv x) = x := by
  by_cases h4 : x = 4 <;> by_cases h5 : x = 5 <;> by_cases h8 : x = 8 <;>
    simp_all [occurrencePerm, occurrenceInv]

def occurrenceRecode : IdeaCoordinate → IdeaCoordinate
  | .inl x => .inl (occurrencePerm x)
  | .inr x => .inr x

def occurrenceMode (i : IdeaCoordinate) : Nat := parallelIdeaMode (occurrenceRecode i)

private theorem occurrenceRecodeInjective {i j : IdeaCoordinate}
    (eq : occurrenceRecode i = occurrenceRecode j) : i = j := by
  cases i <;> cases j
  · exact congrArg Sum.inl ((occurrenceInverse _).symm.trans
      ((congrArg occurrenceInv (Sum.inl.inj eq)).trans (occurrenceInverse _)))
  · cases eq
  · cases eq
  · exact congrArg Sum.inr (Sum.inr.inj eq)

theorem occurrenceModeInjective {i j : IdeaCoordinate} (eq : occurrenceMode i = occurrenceMode j) :
    i = j :=
  occurrenceRecodeInjective (parallelIdeaModeInjective eq)

/-- Body 8 precedes body 4 in rank, even though its identifier is
larger. Identifiers are not a measure of explanatory priority. -/
def occurrenceRank (x : Nat) : Nat := if x = 8 then 3 else x

def occurrenceNext (x : Nat) : Nat := if x = 8 then 4 else chainNext x

def occurrenceAttribute (x : Nat) : Nat := if x = 8 then 1 else chainAttribute x

def occurrenceAssigned (x a : Nat) : Prop := x ≠ 0 ∧ a = occurrenceAttribute x

private theorem occurrenceNextNotEight (x : Nat) : occurrenceNext x ≠ 8 := by
  unfold occurrenceNext chainNext
  split
  · decide
  · split
    · decide
    · split <;> omega

theorem occurrenceNextPreservesAttribute {x : Nat} (hx : 3 ≤ x) :
    occurrenceAttribute (occurrenceNext x) = occurrenceAttribute x := by
  by_cases h : x = 8
  · subst x; rfl
  · unfold occurrenceAttribute
    rw [if_neg (occurrenceNextNotEight x),if_neg h]
    change chainAttribute (if x = 8 then 4 else chainNext x) = chainAttribute x
    rw [if_neg h]
    exact chainAttributePreserved hx

theorem occurrenceNextIncreasesRank (x : Nat) :
    occurrenceRank x < occurrenceRank (occurrenceNext x) := by
  by_cases h : x = 8
  · subst x; decide
  · unfold occurrenceRank
    rw [if_neg h,if_neg (occurrenceNextNotEight x)]
    exact chainNextIncreases x |> fun lt => by simpa [occurrenceNext,h] using lt

def occurrenceCause (c : Nat) : EthicaTarget Nat Bool → Prop
  | .existence x | .operation x _ => 3 ≤ x ∧ c = occurrenceNext x
  | _ => False

abbrev occurrenceBase : EthicaPartI := { parallelBase with
  ofAttribute := occurrenceAssigned
  expressesAttributeDeterminately := occurrenceAssigned
  followsUnderModification := fun (_ : Nat) (p x : Nat) =>
    (p = 1 ∧ x = 2) ∨ (3 ≤ x ∧ p = occurrenceNext x)
  causes := fun (c : Nat) t => c = 0 ∨ occurrenceCause c t
  dependsForKnowledge := fun t (c : Nat) => c = 0 ∨ occurrenceCause c t
  includesInKnowledge := fun t (c : Nat) => c = 0 ∨ occurrenceCause c t
  determinesThis := fun (c x : Nat) _ => c = 0 ∨ (3 ≤ x ∧ c = occurrenceNext x)
  externallyFixesExistence := fun (c x : Nat) => 3 ≤ x ∧ c = occurrenceNext x
  externallyFixesOperation := fun (c x : Nat) => 3 ≤ x ∧ c = occurrenceNext x }

def occurrenceCore : EthicaPartI.CoreModel := by
  let o := parallelCore.property
  exact ⟨occurrenceBase,o.d1,o.d2Cross,o.d3,o.d5,o.a1,o.a2,
    ⟨fun _ _ _ _ => trivial,fun _ _ none _ => none ⟨(0 : Nat),.inl rfl,rfl⟩⟩,
    fun _ _ edge => ⟨edge,edge⟩,o.a5,o.a6,o.a7⟩

def occurrenceEpisode : EthicaPartII.Vocabulary occurrenceBase where
  formsConcept m _ := m = (3 : Nat)
  conceptFollowsThinking m _ := m = (3 : Nat)
  mindActsInConcept m _ := m = (3 : Nat)
  seeminglyReceivesFromIdeatum _ _ := False
  genuineIntrinsicIdeaMark _ := True
  hasIntrinsicIdeaMark i mark :=
    i ≠ (Sum.inl 3 : IdeaCoordinate) ∨ mark ≠ (Sum.inr 99 : IdeaCoordinate)
  ideaHeldBy _ m := m = (3 : Nat) ∨ m = (1 : Nat)
  ideaMode := occurrenceMode
  comprehensiveIdeaOf i g := i = (Sum.inl 0 : IdeaCoordinate) ∧ g = (0 : Nat)
  comprehensiveContent _ _ := True
  formalEssenceInAttribute _ a := a = (1 : Nat)
  objectiveIncludedIn i root := (∃ n : Nat, i = (Sum.inr n : IdeaCoordinate)) ∧
    root = (Sum.inl 0 : IdeaCoordinate)
  ideaRepresentsTemporalExistence i x := i = (Sum.inr x : IdeaCoordinate)
  ideaConnection i j := match (show IdeaCoordinate from i) with
    | .inl c => occurrenceBase.causes c (occurrenceBase.ideatum j)
    | .inr _ => False
  occurrenceRepresentedBy i x _ := i = (Sum.inl 8 : IdeaCoordinate) ∧ x = (4 : Nat)
  primaryIdeaFor i h := i = (Sum.inl 4 : IdeaCoordinate) ∧ h = (3 : Nat)
  divineIdeaQuaMind i h := (i = (Sum.inl 8 : IdeaCoordinate) ∨ i = (Sum.inl 3 : IdeaCoordinate) ∨ i = (Sum.inl 13 : IdeaCoordinate) ∨ i = (Sum.inr 4 : IdeaCoordinate) ∨ i = (Sum.inr 6 : IdeaCoordinate)) ∧ h = (3 : Nat)
  perceivesOccurrenceIdea h i := (i = (Sum.inl 8 : IdeaCoordinate) ∨ i = (Sum.inl 3 : IdeaCoordinate) ∨ i = (Sum.inl 13 : IdeaCoordinate) ∨ i = (Sum.inr 4 : IdeaCoordinate) ∨ i = (Sum.inr 6 : IdeaCoordinate)) ∧ h = (3 : Nat)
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
  particularThought (x : Nat) := occurrenceAssigned x 2
  particularExtension (x : Nat) := x = 8 ∨ chainBodily x
  conceptInvolvesAttribute := occurrenceBase.ofAttribute
  objectOccurrence := episodeII.objectOccurrence
  partOfInfiniteIntellect := episodeII.partOfInfiniteIntellect
  directMindObject := episodeII.directMindObject
  formalCauseAsAttribute g a target :=
    g = (0 : Nat) ∧ ∃ x, target = .existence x ∧ occurrenceBase.ofAttribute x a

/-- The II.9c scope is the actual bodily occurrence at 4. Its effect
is 8; its finite formal predecessor is precisely the idea of 4. -/
theorem occurrenceBridges : EthicaPartII.ObjectOccurrenceBridges occurrenceEpisode := by
  constructor
  · intro g r x o j hg full actual tag finite occurs
    have x4 : x = (4 : Nat) := occurs
    subst x
    exact ⟨Sum.inl 8,⟨rfl,rfl⟩,⟨(8 : Nat),rfl,chainFinite 8 (by decide)⟩,trivial⟩
  · intro x o i h
    have x4 : x = (4 : Nat) := h.2
    have i8 : i = (Sum.inl 8 : IdeaCoordinate) := h.1
    subst i; subst x
    exact ⟨(8 : Nat),rfl,.inr ⟨by decide,rfl⟩⟩
  · intro x o i j p tag h occurs edge formal
    have x4 : x = (4 : Nat) := h.2
    have i8 : i = (Sum.inl 8 : IdeaCoordinate) := h.1
    subst i; subst x
    rcases formal with zero | pred
    · exact False.elim ((parallelModeIsThought (occurrenceRecode p)).1 zero)
    · have pm : occurrenceMode p = occurrenceMode (Sum.inl 4) := pred.2
      have pi := occurrenceModeInjective pm
      subst p
      rfl

theorem occurrenceParallelWitness :
    occurrenceEpisode.objectOccurrence (4 : Nat) false ∧
    occurrenceEpisode.occurrenceRepresentedBy (Sum.inl 8) (4 : Nat) false ∧
    occurrenceEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 8) ∧
    occurrenceBase.ofAttribute (4 : Nat) (1 : Nat) ∧
    occurrenceBase.ofAttribute (8 : Nat) (1 : Nat) ∧
    occurrenceBase.causes (4 : Nat) (.existence (8 : Nat)) ∧
    occurrenceEpisode.ideaConnection (Sum.inl 4) (Sum.inl 8) ∧
    occurrenceBase.causes (occurrenceEpisode.ideaMode (Sum.inl 4))
      (.existence (occurrenceEpisode.ideaMode (Sum.inl 8))) ∧
    occurrenceBase.determinesThis (occurrenceEpisode.ideaMode (Sum.inl 4))
      (occurrenceEpisode.ideaMode (Sum.inl 8)) false := by
  exact ⟨rfl,⟨rfl,rfl⟩,⟨.inl rfl,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,
    .inr ⟨by decide,rfl⟩,.inr ⟨by decide,rfl⟩,.inr ⟨by decide,rfl⟩,.inr ⟨by decide,rfl⟩⟩


theorem occurrenceFinitePredecessorWithAttribute (w : occurrenceBase.Case)
    (s : occurrenceBase.FiniteOperativeState w) :
    ∃ p, occurrenceBase.FiniteOperativePredecessor w p s ∧
      occurrenceRank s.val.1 < occurrenceRank p.val.1 ∧
      occurrenceAttribute p.val.1 = occurrenceAttribute s.val.1 := by
  let x : Nat := s.val.1
  have hx : 3 ≤ x := s.property.1.2.1
  have ge : 3 ≤ occurrenceNext x := by
    unfold occurrenceNext
    split
    · decide
    · exact Nat.le_trans hx (Nat.le_of_lt (chainNextIncreases x))
  let p : occurrenceBase.FiniteOperativeState w :=
    ⟨(occurrenceNext x,s.val.2),chainFinite _ ge,trivial⟩
  have strict := occurrenceNextIncreasesRank x
  have ne : occurrenceNext x ≠ x := fun eq => (Nat.lt_irrefl _) (eq ▸ strict)
  exact ⟨p,⟨ne,.inr ⟨hx,rfl⟩,.inr ⟨hx,rfl⟩⟩,strict,occurrenceNextPreservesAttribute hx⟩

theorem occurrenceI28 (w : occurrenceBase.Case) (s : occurrenceBase.FiniteOperativeState w) :
    ∃ run : Nat → occurrenceBase.FiniteOperativeState w,
      run 0 = s ∧ ∀ i, occurrenceBase.FiniteOperativePredecessor w (run (i+1)) (run i) ∧
        occurrenceRank (run i).val.1 < occurrenceRank (run (i+1)).val.1 ∧
        occurrenceAttribute (run (i+1)).val.1 = occurrenceAttribute s.val.1 := by
  classical
  let step (r : occurrenceBase.FiniteOperativeState w) :=
    Classical.choose (occurrenceFinitePredecessorWithAttribute w r)
  let run : Nat → occurrenceBase.FiniteOperativeState w := Nat.rec s (fun _ r => step r)
  have stepSpec (n : Nat) :
      occurrenceBase.FiniteOperativePredecessor w (run (n+1)) (run n) ∧
        occurrenceRank (run n).val.1 < occurrenceRank (run (n+1)).val.1 ∧
        occurrenceAttribute (run (n+1)).val.1 = occurrenceAttribute (run n).val.1 :=
    Classical.choose_spec (occurrenceFinitePredecessorWithAttribute w (run n))
  have stable : ∀ n, occurrenceAttribute (run n).val.1 = occurrenceAttribute s.val.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ i ih => exact (stepSpec i).2.2.trans ih
  exact ⟨run,rfl,fun i => ⟨(stepSpec i).1,(stepSpec i).2.1,stable (i+1)⟩⟩

private theorem occurrenceInvFinite {n : Nat} (h : 3 ≤ n) : 3 ≤ occurrenceInv n := by
  unfold occurrenceInv
  split <;> try split <;> try split
  all_goals omega

theorem occurrenceFiniteIdeaLaws : EthicaPartII.FiniteIdeaBridges occurrenceEpisode := by
  constructor
  · intro i actual
    obtain ⟨x,tag,fx⟩ := actual
    have hi := existenceTag i x tag
    subst i
    change occurrenceBase.FiniteDeterminate (4*occurrencePerm x+203)
    exact chainFinite _ (by omega)
  · intro w i op p actual caused determined
    obtain ⟨x,tag,fx⟩ := actual
    have hi := existenceTag i x tag
    subst i
    change Nat at x
    have fp : (3 : Nat) ≤ (show Nat from p.val.1) := p.property.1.2.1
    rcases caused with zero | prior
    · change (show Nat from p.val.1) = 0 at zero
      omega
    let k := occurrencePerm x
    have pm : (p.val.1 : Nat) = 4*(k+1)+203 := by
      have eq : (p.val.1 : Nat) = occurrenceNext (4*k+203) := prior.2
      have no8 : 4*k+203 ≠ 8 := by omega
      have no4 : 4*k+203 ≠ 4 := by omega
      have no104 : 4*k+203 ≠ 104 := by omega
      calc
        _ = occurrenceNext (4*k+203) := eq
        _ = 4*(k+1)+203 := by
          rw [occurrenceNext, if_neg no8, chainNext, if_neg no4, if_neg no104]
          change 4*k+203+4 = 4*(k+1)+203
          omega
    let y := occurrenceInv (k+1)
    have xn : 3 ≤ x := fx.2.1
    have kf : 3 ≤ k := by
      change 3 ≤ occurrencePerm x
      unfold occurrencePerm
      split <;> try split <;> try split
      all_goals omega
    refine ⟨Sum.inl y,⟨y,rfl,chainFinite _ (occurrenceInvFinite (Nat.le_trans kf (Nat.le_succ k)))⟩,?_⟩
    change 4*occurrencePerm y+203 = (p.val.1 : Nat)
    show 4*occurrencePerm (occurrenceInv (k+1))+203 = (p.val.1 : Nat)
    rw [occurrenceInverse']
    exact pm.symm

def occurrenceDerivation : EthicaPartII.DerivationBridges occurrenceEpisode where
  followsInMind ps q h := ps = [(Sum.inr 4 : IdeaCoordinate)] ∧
    q = (Sum.inr 6 : IdeaCoordinate) ∧ h = (3 : Nat)
  followsQuaMind ps q h := ps = [(Sum.inr 4 : IdeaCoordinate)] ∧
    q = (Sum.inr 6 : IdeaCoordinate) ∧ h = (3 : Nat)
  b40ScopedDerivation _ _ _ d _ := d
  b40ConclusionRemainsInMind _ _ _ d := ⟨.inr (.inr (.inr (.inr d.2.1))),d.2.2⟩
  b40IntrinsicMarksPreserved _ _ _ d _ _ _ :=
    .inl (fun wrong => Sum.noConfusion (d.2.1.symm.trans wrong))

def occurrenceAffect : EthicaPartIII.Vocabulary occurrenceEpisode where
  causallyContributes h e := occurrenceBase.EffectFollowsFromNature h e ∨ e = Nat.succ (Nat.succ h)
  clearFromCauseAlone := occurrenceBase.EffectFollowsFromNature
  effectIn e h := e = Nat.succ (Nat.succ h)
  isBodilyModificationOf e b := (e : Nat) = Nat.succ b
  ideaOfModification i e := occurrenceBase.ideatum i = .existence e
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
theorem occurrenceActualMindDerivesAnotherEssenceAndActs :
    occurrenceDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
    (Sum.inr 4 : IdeaCoordinate) ≠ Sum.inr 6 ∧
    occurrenceBase.ideatum (Sum.inr 6) = .essence (6 : Nat) ∧
    occurrenceEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) ∧
    occurrenceEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) ∧
    occurrenceEpisode.AdequateIdea (Sum.inr 4) ∧ occurrenceEpisode.AdequateIdea (Sum.inr 6) ∧
    occurrenceAffect.AdequateCause (3 : Nat) (occurrenceEpisode.ideaMode (Sum.inr 6)) ∧
    occurrenceAffect.Acts (3 : Nat) (occurrenceEpisode.ideaMode (Sum.inr 6)) ∧
    occurrenceAffect.Suffers (3 : Nat) (5 : Nat) := by
  have derive : occurrenceDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) :=
    ⟨rfl,rfl,rfl⟩
  have seen4 : occurrenceEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) :=
    ⟨.inr (.inr (.inr (.inl rfl))),rfl⟩
  have seen6 : occurrenceEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) :=
    ⟨.inr (.inr (.inr (.inr rfl))),rfl⟩
  have adequate4 : occurrenceEpisode.AdequateIdea (Sum.inr 4) :=
    fun _ _ => .inl (fun wrong => Sum.noConfusion wrong)
  have adequate6 : occurrenceEpisode.AdequateIdea (Sum.inr 6) :=
    fun _ _ => .inl (fun wrong => Sum.noConfusion wrong)
  have action : occurrenceBase.EffectFollowsFromNature (3 : Nat)
      (occurrenceEpisode.ideaMode (Sum.inr 6)) := .inr (.inr ⟨rfl,rfl⟩)
  have adequateCause : occurrenceAffect.AdequateCause (3 : Nat)
      (occurrenceEpisode.ideaMode (Sum.inr 6)) := ⟨.inl action,action⟩
  have passive : occurrenceAffect.Suffers (3 : Nat) (5 : Nat) := by
    refine ⟨.inl rfl,.inr rfl,?_⟩
    rintro (direct | finite)
    · exact (by decide : (3 : Nat) ≠ 0) direct.1
    · rcases finite with step | special
      · exact (by decide : (5 : Nat) ≠ 4) step.2
      · exact (by decide : (5 : Nat) ≠ 106) special.2
  exact ⟨derive,by decide,rfl,seen4,seen6,adequate4,adequate6,
    adequateCause,⟨action,adequateCause⟩,passive⟩


theorem occurrenceIdeaHasThoughtAttribute (i : IdeaCoordinate) :
    occurrenceBase.ofAttribute (occurrenceEpisode.ideaMode i) (2 : Nat) := by
  have old := parallelModeIsThought (occurrenceRecode i)
  have different : occurrenceMode i ≠ 8 := by
    cases i with
    | inl x =>
      change 4*occurrencePerm x+203 ≠ 8
      omega
    | inr x =>
      change (if x = 4 then 104 else if x = 6 then 106 else 4*x+201) ≠ 8
      split
      · decide
      · split <;> omega
  refine ⟨old.1,?_⟩
  change (2 : Nat) = occurrenceAttribute (occurrenceMode i)
  rw [occurrenceAttribute,if_neg different]
  exact old.2

theorem occurrenceFormalCauseIsOnlyThought (g : Nat) (i : IdeaCoordinate)
    (hg : occurrenceBase.God g) :
    occurrenceEpisode.formalCauseAsAttribute g (2 : Nat)
      (.existence (occurrenceEpisode.ideaMode i)) ∧
    ∀ a, occurrenceEpisode.formalCauseAsAttribute g a
      (.existence (occurrenceEpisode.ideaMode i)) → a = (2 : Nat) := by
  have own := occurrenceIdeaHasThoughtAttribute i
  refine ⟨⟨hg.1.1,_,rfl,own⟩,?_⟩
  rintro a ⟨_,x,eq,hx⟩
  have same := EthicaTarget.existence.inj eq
  subst x
  exact hx.2.trans own.2.symm

theorem occurrenceFormalPredecessorUnique (p : IdeaCoordinate)
    (h : occurrenceBase.causes (occurrenceEpisode.ideaMode p)
      (.existence (occurrenceEpisode.ideaMode (Sum.inl 8)))) :
    p = Sum.inl 4 := by
  rcases h with zero | prior
  · exact False.elim ((occurrenceIdeaHasThoughtAttribute p).1 zero)
  · exact occurrenceModeInjective prior.2


end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.occurrenceCore
#print axioms EthicaClosed.Audit.occurrenceModeInjective
#print axioms EthicaClosed.Audit.occurrenceNextPreservesAttribute
#print axioms EthicaClosed.Audit.occurrenceNextIncreasesRank
#print axioms EthicaClosed.Audit.occurrenceBridges
#print axioms EthicaClosed.Audit.occurrenceParallelWitness

#print axioms EthicaClosed.Audit.occurrenceI28
#print axioms EthicaClosed.Audit.occurrenceFiniteIdeaLaws

#print axioms EthicaClosed.Audit.occurrenceActualMindDerivesAnotherEssenceAndActs

#print axioms EthicaClosed.Audit.occurrenceIdeaHasThoughtAttribute
#print axioms EthicaClosed.Audit.occurrenceFormalCauseIsOnlyThought
#print axioms EthicaClosed.Audit.occurrenceFormalPredecessorUnique
