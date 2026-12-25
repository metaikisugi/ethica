import Ethica.Closed.JoinedSeedAudit

namespace EthicaClosed.Audit
open EthicaPartI EthicaPartI.Audit EthicaPartII EthicaPartII.Audit

/-- Change the actual attribution, not only the labels on two copies
of the same attribute. The bodily bearer is still 4; the love mode
is the distinct formal mode 104 of the bodily essence idea. -/
def splitAssigned (x a : Nat) : Prop :=
  x ≠ 0 ∧ a = (if x = 4 then 1 else 2)

abbrev splitBase : EthicaPartI := { taggedBase with
  ofAttribute := splitAssigned
  expressesAttributeDeterminately := splitAssigned
  thoughtAttribute := fun a : Nat => a = 2
  physicalBody := fun x : Nat => x = 4
  isLove := fun x : Nat => x = 104 ∨ x = 106
  followsFromFiniteNature := fun x y : Nat =>
    taggedBase.followsFromFiniteNature x y ∨ (x = 3 ∧ y = 106) }

/-- The original Core did not settle the disputed attribution.
It is kept unchanged as a set of laws. -/
def splitCore : EthicaPartI.CoreModel :=
  ⟨splitBase,by
    let o := taggedExtended.val.property
    exact ⟨o.d1,(fun k b t _ thought => o.d2Cross k b t trivial thought),
      o.d3,o.d5,o.a1,o.a2,o.a3,o.a4,o.a5,o.a6,o.a7⟩⟩

def splitEpisode : EthicaPartII.Vocabulary splitBase where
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
    | .inl c => splitBase.causes c (splitBase.ideatum j)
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
  particularThought (x : Nat) := (10 : Nat) ≤ x
  particularExtension (x : Nat) := x = 4
  conceptInvolvesAttribute := splitBase.ofAttribute
  objectOccurrence := episodeII.objectOccurrence
  partOfInfiniteIntellect := episodeII.partOfInfiniteIntellect
  directMindObject := episodeII.directMindObject
  formalCauseAsAttribute g a target :=
    g = (0 : Nat) ∧ ∃ x, target = .existence x ∧ splitBase.ofAttribute x a


/-- This split actually retains the local I.31 attribution condition
for all thought acts, including the newly separated love mode. -/
theorem splitActUsesThoughtAttribute (g x : Nat)
    (god : splitBase.God g) (act : splitBase.ActOfThought x) :
    ∃ a, splitBase.AttributeOf a g ∧ splitBase.thoughtAttribute a ∧
      splitBase.ofAttribute x a := by
  have g0 : g = 0 := god.1.1
  obtain one | two | three | love := act
  all_goals
    refine ⟨(2 : Nat),g0,rfl,?_⟩
    change splitAssigned x 2
    first
    | change x = 1 at one
      subst x
      exact ⟨by decide,rfl⟩
    | change x = 2 at two
      subst x
      exact ⟨by decide,rfl⟩
    | change x = 3 at three
      subst x
      exact ⟨by decide,rfl⟩
    | change x = 104 ∨ x = 106 at love
      rcases love with eq | eq <;> subst x <;> exact ⟨by decide,rfl⟩

/-- The b06 attribution-to-cause and cause-to-concept clauses share
the very same partial interpretation, not separate toy structures. -/
theorem splitAssignedModeHasFormalCause (g a x : Nat)
    (god : splitBase.God g) (own : splitBase.ofAttribute x a) :
    splitEpisode.formalCauseAsAttribute g a (.existence x) :=
  ⟨god.1.1,x,rfl,own⟩

theorem splitFormalCauseIsExclusive (g x a : Nat) (own : splitBase.ofAttribute x a) :
    ∀ d, splitEpisode.formalCauseAsAttribute g d (.existence x) → d = a := by
  rintro d ⟨_,q,same,assigned⟩
  have qx : x = q := EthicaTarget.existence.inj same
  subst q
  exact assigned.2.trans own.2.symm

/-- The same actual finite mind still has its body and perceives a
literal essence idea of it. Their attributes differ although the
formal idea is about that very body. This is a simultaneous fragment,
not a reconstructed ExtendedModel. -/
theorem splitActualBodyAndLoveHaveDistinctCauses :
    splitEpisode.directMindObject (3 : Nat) (4 : Nat) ∧
    splitEpisode.perceivesOccurrenceIdea (3 : Nat) (.inr 4) ∧
    splitBase.ideatum (.inr 4) = .essence (4 : Nat) ∧
    splitEpisode.ideaMode (.inr 4) = (104 : Nat) ∧
    splitBase.Exists (4 : Nat) ∧ splitBase.Exists (104 : Nat) ∧
    splitEpisode.Body (4 : Nat) ∧ splitBase.ActOfThought (104 : Nat) ∧ ¬ splitBase.ActOfThought (4 : Nat) ∧
    1 ≠ (2 : Nat) ∧
    splitEpisode.formalCauseAsAttribute (0 : Nat) (1 : Nat) (.existence (4 : Nat)) ∧
    splitEpisode.formalCauseAsAttribute (0 : Nat) (2 : Nat) (.existence (104 : Nat)) ∧
    (∀ a, splitEpisode.formalCauseAsAttribute (0 : Nat) a (.existence (4 : Nat)) → a = (1 : Nat)) ∧
    (∀ a, splitEpisode.formalCauseAsAttribute (0 : Nat) a (.existence (104 : Nat)) → a = (2 : Nat)) := by
  have hg : splitBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have ownB : splitBase.ofAttribute (4 : Nat) (1 : Nat) := ⟨by decide,rfl⟩
  have ownM : splitBase.ofAttribute (104 : Nat) (2 : Nat) := ⟨by decide,rfl⟩
  have body : splitEpisode.Body (4 : Nat) :=
    ⟨⟨(0 : Nat),⟨rfl,rfl⟩,by decide,rfl⟩,(0 : Nat),(1 : Nat),hg,rfl,rfl,ownB,ownB⟩
  have notAct : ¬ splitBase.ActOfThought (4 : Nat) := by
    rintro (h | h | h | h)
    · exact (by decide : (4 : Nat) ≠ 1) h
    · exact (by decide : (4 : Nat) ≠ 2) h
    · exact (by decide : (4 : Nat) ≠ 3) h
    · rcases h with eq | eq
      · exact (by decide : (4 : Nat) ≠ 104) eq
      · exact (by decide : (4 : Nat) ≠ 106) eq
  exact ⟨⟨rfl,rfl⟩,⟨.inr (.inr (.inl rfl)),rfl⟩,rfl,rfl,trivial,trivial,body,.inr (.inr (.inr (.inl rfl))),notAct,
    by decide,splitAssignedModeHasFormalCause 0 1 4 hg ownB,
    splitAssignedModeHasFormalCause 0 2 104 hg ownM,
    splitFormalCauseIsExclusive 0 4 1 ownB,splitFormalCauseIsExclusive 0 104 2 ownM⟩

/-- Add a distinct, literal essence idea to the same mind, rather
than retagging an existence idea as essence. The derivation is not
the old 13-to-4 derivation reversed. -/
def splitDerivation : EthicaPartII.DerivationBridges splitEpisode where
  followsInMind ps q h := ps = [(Sum.inr 4 : IdeaCoordinate)] ∧
    q = (Sum.inr 6 : IdeaCoordinate) ∧ h = (3 : Nat)
  followsQuaMind ps q h := ps = [(Sum.inr 4 : IdeaCoordinate)] ∧
    q = (Sum.inr 6 : IdeaCoordinate) ∧ h = (3 : Nat)
  b40ScopedDerivation _ _ _ d _ := d
  b40ConclusionRemainsInMind _ _ _ d := ⟨.inr (.inr (.inr d.2.1)),d.2.2⟩
  b40IntrinsicMarksPreserved _ _ _ d _ _ _ :=
    .inl (fun wrong => Sum.noConfusion (d.2.1.symm.trans wrong))

def splitAffect : EthicaPartIII.Vocabulary splitEpisode where
  causallyContributes h e := splitBase.EffectFollowsFromNature h e ∨ e = Nat.succ (Nat.succ h)
  clearFromCauseAlone := splitBase.EffectFollowsFromNature
  effectIn e h := e = Nat.succ (Nat.succ h)
  isBodilyModificationOf e b := (e : Nat) = Nat.succ b
  ideaOfModification i e := splitBase.ideatum i = .existence e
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
theorem splitActualMindDerivesAnotherEssenceAndActs :
    splitDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) ∧
    (Sum.inr 4 : IdeaCoordinate) ≠ Sum.inr 6 ∧
    splitBase.ideatum (Sum.inr 6) = .essence (6 : Nat) ∧
    splitEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) ∧
    splitEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) ∧
    splitEpisode.AdequateIdea (Sum.inr 4) ∧ splitEpisode.AdequateIdea (Sum.inr 6) ∧
    splitAffect.AdequateCause (3 : Nat) (splitEpisode.ideaMode (Sum.inr 6)) ∧
    splitAffect.Acts (3 : Nat) (splitEpisode.ideaMode (Sum.inr 6)) ∧
    splitAffect.Suffers (3 : Nat) (5 : Nat) := by
  have derive : splitDerivation.followsInMind [Sum.inr 4] (Sum.inr 6) (3 : Nat) :=
    ⟨rfl,rfl,rfl⟩
  have seen4 := splitActualBodyAndLoveHaveDistinctCauses.2.1
  have seen6 : splitEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 6) :=
    ⟨.inr (.inr (.inr rfl)),rfl⟩
  have adequate4 : splitEpisode.AdequateIdea (Sum.inr 4) :=
    fun _ _ => .inl (fun wrong => Sum.noConfusion wrong)
  have adequate6 : splitEpisode.AdequateIdea (Sum.inr 6) :=
    fun _ _ => .inl (fun wrong => Sum.noConfusion wrong)
  have action : splitBase.EffectFollowsFromNature (3 : Nat)
      (splitEpisode.ideaMode (Sum.inr 6)) := .inr (.inr ⟨rfl,rfl⟩)
  have adequateCause : splitAffect.AdequateCause (3 : Nat)
      (splitEpisode.ideaMode (Sum.inr 6)) := ⟨.inl action,action⟩
  have passive : splitAffect.Suffers (3 : Nat) (5 : Nat) := by
    refine ⟨.inl rfl,.inr rfl,?_⟩
    rintro (direct | finite)
    · exact (by decide : (3 : Nat) ≠ 0) direct.1
    · rcases finite with step | special
      · exact (by decide : (5 : Nat) ≠ 4) step.2
      · exact (by decide : (5 : Nat) ≠ 106) special.2
  exact ⟨derive,by decide,rfl,seen4,seen6,adequate4,adequate6,
    adequateCause,⟨action,adequateCause⟩,passive⟩

/-- Keeping the inherited single successor chain is incompatible with
the specific split if an attributed finite mode must be grounded by
an infinite or finite mode in the same attribute (I.28 hypotheses).
This witness pinpoints the branch at body 4, rather than declaring the
source theorem or the whole theory inconsistent. -/
theorem splitOldSuccessorLosesSameAttributeAtBody :
    splitBase.FiniteDeterminate (4 : Nat) ∧
    splitBase.ofAttribute (4 : Nat) (1 : Nat) ∧
    splitBase.followsUnderModification (1 : Nat) (5 : Nat) (4 : Nat) ∧
    ¬ splitBase.followsDirectFromAttribute (1 : Nat) (4 : Nat) ∧
    ¬ ∃ p, splitBase.ofAttribute p (1 : Nat) ∧
      splitBase.followsUnderModification (1 : Nat) p (4 : Nat) := by
  have live : splitBase.FiniteDeterminate (4 : Nat) := taggedFinite 4 (by decide)
  refine ⟨live,⟨by decide,rfl⟩,.inr ⟨by decide,rfl⟩,(by change ¬ ((4 : Nat) = 1); decide),?_⟩
  rintro ⟨p,own,root⟩
  change Nat at p
  change ((p : Nat) = 1 ∧ (4 : Nat) = 2) ∨ (3 ≤ (4 : Nat) ∧ (p : Nat) = 4+1) at root
  rcases root with impossible | next
  · exact (by decide : (4 : Nat) ≠ 2) impossible.2
  · have p5 : (p : Nat) = 5 := next.2
    subst p
    exact (by decide : (1 : Nat) ≠ 2) own.2

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.splitActUsesThoughtAttribute
#print axioms EthicaClosed.Audit.splitActualBodyAndLoveHaveDistinctCauses

#print axioms EthicaClosed.Audit.splitActualMindDerivesAnotherEssenceAndActs

#print axioms EthicaClosed.Audit.splitOldSuccessorLosesSameAttributeAtBody
