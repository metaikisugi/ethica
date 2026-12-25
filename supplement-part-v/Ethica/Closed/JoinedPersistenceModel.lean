import Ethica.Closed.FormalIdeas
import Ethica.Closed.ParallelRepresentation
import Ethica.Closed.ScopedAgency
import Ethica.PartIII.AgencyAudit

namespace EthicaClosed.Audit
open EthicaPartI.Audit EthicaPartII.Audit

/-- A single actual inhabitant of the complete Part I registry, the
Part II Core/initial bridge registry, and all fields of ThroughII.
It is not a model of every later Part II module. -/
def joinedII : ThroughII where
  I := taggedExtended
  II := taggedII
  inherence := ⟨fun _ h => ⟨h,h⟩,fun _ _ h => ⟨h.2,h.2⟩⟩
  representation := ⟨fun x _ => ⟨Sum.inl x,rfl⟩⟩
  explanation := FormalExplanationLaws.attributeReading taggedEpisode

def pilotAffect : EthicaPartIII.Vocabulary taggedEpisode where
  causallyContributes h e := taggedBase.EffectFollowsFromNature h e ∨ e = Nat.succ (Nat.succ h)
  clearFromCauseAlone := taggedBase.EffectFollowsFromNature
  effectIn e h := e = Nat.succ (Nat.succ h)
  isBodilyModificationOf e b := (e : Nat) = Nat.succ b
  ideaOfModification i e := taggedBase.ideatum i = .existence e
  capacityAt x t := bif t then Nat.succ x else (x : Nat)
  supportsExercise e b := (e : Nat) = Nat.succ b
  impedesExercise _ _ := False
  bodilyChangeBetween _ l r := l ≠ r
  preservesTrace _ _ _ _ := False
  preservesImage _ _ _ _ := False

def pilotPersistence : EthicaPartIII.ConatusVocabulary pilotAffect where
  remainsWithin c x := c = x
  destroys c x := Nat.le 3 x ∧ (c : Nat) = Nat.succ x
  definitionAffirmsNature := taggedBase.Exists
  cooccursInBearer c x b := c = b ∧ x = b
  opposes x c := Nat.le 3 x ∧ (c : Nat) = Nat.succ x
  tendsToPersist x := x ≠ Nat.zero
  effectOfActualEssence := taggedBase.EffectFollowsFromNature
  effectOfPersistence := taggedBase.EffectFollowsFromNature

theorem pilotPersistenceLaws : pilotPersistence.ConatusBridges where
  b04DefinitionAffirms _ actual := actual
  b04AffirmationPrecludesInternalDestruction := by
    intro x c _ internal kill
    change c = x at internal
    change Nat.le 3 x ∧ c = Nat.succ x at kill
    exact Nat.succ_ne_self x (kill.2.symm.trans internal)
  b05CooccurringDestroyerWouldDestroyFromWithin := by
    intro x y b kill both
    change x = b ∧ y = b at both
    change Nat.le 3 y ∧ x = Nat.succ y at kill
    exact (Nat.succ_ne_self y (kill.2.symm.trans (both.1.trans both.2.symm))).elim
  b06RepelsWhatWouldDestroy _ _ _ kill _ _ := kill
  b06PowerInOppositionManifestsPersistence _ _ _ _ _ expresses _ _ := expresses.1
  b07ActualEssenceIdentifiesEffectsOfThisNature _ _ _ := Iff.rfl
  b07PowerWithThisDeterminateNatureHasSameEffect _ _ _ _ _ := Iff.rfl

def pilotDuration : EthicaPartIII.PersistenceBridges pilotPersistence where
  intrinsicTerminationAt _ _ := False
  destructionByTime c x t := (Nat.le 3 x ∧ (c : Nat) = Nat.succ x) ∧ t = true
  b08FixedIntrinsicEndRequiresInternalDestroyer _ _ _ falseCase := falseCase.elim
  b08AbsentLaterNeedsDestruction := by
    intro w t v x _ _ _ absent
    have notEarly : v ≠ false := fun early => absent (Or.inr early)
    have late : v = true := by cases v <;> simp_all
    have notSmall : ¬ Nat.lt x 3 := fun small => absent (Or.inl small)
    have hx : Nat.le 3 x := Nat.le_of_not_gt notSmall
    exact ⟨Nat.succ x,⟨hx,rfl⟩,⟨⟨hx,rfl⟩,late⟩⟩

def joinedIIIPersistence : ThroughIIIPersistence where
  toThroughII := joinedII
  affect := pilotAffect
  conatus := pilotPersistence
  conatusLaws := pilotPersistenceLaws
  duration := pilotDuration

/-- God, a distinct finite being, and its genuine external termination
coexist with ontological inherence and the formal/represented roles.
There is no intrinsic termination. -/
theorem joinedHasFiniteAndExternalTermination :
    taggedBase.God (0 : Nat) ∧
    taggedBase.FiniteDeterminate (3 : Nat) ∧
    ¬ taggedBase.Substance (3 : Nat) ∧
    pilotPersistence.tendsToPersist (3 : Nat) ∧
    taggedBase.existsAtTime false false (3 : Nat) ∧
    ¬ taggedBase.existsAtTime false true (3 : Nat) ∧
    (∃ c, ¬ pilotPersistence.remainsWithin c (3 : Nat) ∧
      pilotPersistence.destroys c (3 : Nat) ∧ pilotDuration.destructionByTime c (3 : Nat) true) ∧
    ∀ t, ¬ pilotDuration.intrinsicTerminationAt (3 : Nat) t := by
  have finite := taggedFinite 3 (by decide)
  exact ⟨mixedGodAt (O := Bool),finite,fun h => (by decide : (3 : Nat) ≠ 0) h.1,
    joinedIIIPersistence.III06 (3 : Nat) finite,.inr rfl,
    (by change ¬ ((3 : Nat) < 3 ∨ true = false); decide),
    ⟨(4 : Nat),
      (by change (4 : Nat) ≠ 3; decide),
      ⟨Nat.le_refl _,rfl⟩,⟨⟨Nat.le_refl _,rfl⟩,rfl⟩⟩,
    (joinedIIIPersistence.III08 (3 : Nat) finite).1⟩

/-- The actual-object correspondence is not satisfied by making both
orders indiscriminately true. -/
theorem joinedParallelOrderIsNontrivial :
    joinedII.IdeaEdge (4 : Nat) (3 : Nat) ∧ ¬ joinedII.IdeaEdge (3 : Nat) (4 : Nat) := by
  have directed : taggedBase.causes (4 : Nat) (.existence (3 : Nat)) :=
    .inr ⟨by decide,.inl rfl⟩
  have notReverse : ¬ taggedBase.causes (3 : Nat) (.existence (4 : Nat)) := by
    change ¬ ((3 : Nat) = 0 ∨
      (3 ≤ (4 : Nat) ∧ ((3 : Nat) = 4+1 ∨ ((4 : Nat) = 4 ∧ 6 ≤ (3 : Nat) ∧ (3 : Nat) ≤ 9))))
    decide
  exact ⟨(joinedII.II07Actual (4 : Nat) (3 : Nat) trivial trivial).mp directed,
    fun e => notReverse ((joinedII.II07Actual (3 : Nat) (4 : Nat) trivial trivial).mpr e)⟩

/-- The earlier pilot audit pinpoints two requirements that cannot be
added to this very model. This is not an inconsistency theorem for
all interpretations of Parts I–III. -/
theorem joinedPilotDoesNotValidateWholePartIII :
    ¬ Nonempty (EthicaPartIII.AttrDeterminationBridges joinedII.II.val.val) ∧
    ¬ Nonempty (EthicaPartIII.AgencyBridges joinedII.II.val.val joinedIIIPersistence.affect) :=
  ⟨EthicaPartIII.Audit.taggedAttributesDoNotSeparate,
    EthicaPartIII.Audit.taggedFormalEffectDoesNotTransferToPerson _⟩

def pilotScopedAgency : ScopedAgencyLaws pilotAffect where
  mentalRealization h i f e := h = (3 : Nat) ∧
    taggedBase.EffectFollowsFromNature (taggedEpisode.ideaMode i) f ∧
    ((taggedEpisode.AdequateIdea i ∧ e = (4 : Nat)) ∨
      (¬ taggedEpisode.AdequateIdea i ∧ e = (5 : Nat)))
  adequateScope _ i := taggedEpisode.AdequateIdea i
  widenedScope _ i := ¬ taggedEpisode.AdequateIdea i
  perceptIsActual _ _ _ := trivial
  realizeFormalEffect := by
    intro h i f qua formal
    classical
    by_cases adequate : taggedEpisode.AdequateIdea i
    · exact ⟨(4 : Nat),qua.2,formal,.inl ⟨adequate,rfl⟩⟩
    · exact ⟨(5 : Nat),qua.2,formal,.inr ⟨adequate,rfl⟩⟩
  sufficientScope _ _ _ h := h
  insufficientScope _ _ _ h := h
  adequateRealization := by
    intro h i f e r sufficient
    obtain ⟨eh,_,result⟩ := r
    have e4 := (result.resolve_right (fun hr => hr.1 sufficient)).2
    subst h; subst e
    have caused : taggedBase.EffectFollowsFromNature (3 : Nat) (4 : Nat) :=
      .inr ⟨by decide,rfl⟩
    exact ⟨caused,.inl caused,caused⟩
  partialRealization := by
    intro h i f e r insufficient
    obtain ⟨eh,_,result⟩ := r
    have e5 := (result.resolve_left (fun hl => insufficient hl.1)).2
    subst h; subst e
    have external : ¬ taggedBase.EffectFollowsFromNature (3 : Nat) (5 : Nat) := by
      intro cause
      exact cause.elim (fun a => (by decide : (3 : Nat) ≠ 0) a.1)
        (fun a => (by decide : (5 : Nat) ≠ 4) a.2)
    exact ⟨.inl rfl,.inr rfl,external⟩

def joinedIIIAgency : ThroughIIIAgency where
  toThroughIIIPersistence := joinedIIIPersistence
  agency := pilotScopedAgency
  individuals := taggedHumanEssence
  constitution := taggedMindConstitution
  mentalPart := taggedMindPart

/-- Both branches have actual witnesses in the same mind. The
adequate mode 104 has formal effect 105, which is realized by act 4.
The incomplete idea has a different locally realized passion. -/
theorem joinedHasActionAndPassion :
    pilotAffect.Acts (3 : Nat) (4 : Nat) ∧
    pilotAffect.Suffers (3 : Nat) (5 : Nat) := by
  let q : IdeaCoordinate := .inr 4
  let p : IdeaCoordinate := .inl 3
  have qSeen : taggedEpisode.perceivesOccurrenceIdea (3 : Nat) q := ⟨.inr (.inr rfl),rfl⟩
  have pSeen : taggedEpisode.perceivesOccurrenceIdea (3 : Nat) p := ⟨.inl rfl,rfl⟩
  have qAdequate : taggedEpisode.AdequateIdea q :=
    fun _ _ => .inl (fun h => Sum.noConfusion h)
  have pIncomplete : ¬ taggedEpisode.AdequateIdea p := by
    intro complete
    exact (complete (Sum.inr 99) trivial).elim (fun a => a rfl) (fun a => a rfl)
  have qCause : pilotScopedAgency.causedThroughIdea (3 : Nat) q (4 : Nat) :=
    ⟨(105 : Nat),.inr ⟨by decide,rfl⟩,rfl,.inr ⟨by decide,rfl⟩,.inl ⟨qAdequate,rfl⟩⟩
  have pCause : pilotScopedAgency.causedThroughIdea (3 : Nat) p (5 : Nat) :=
    ⟨(14 : Nat),.inr ⟨by decide,rfl⟩,rfl,.inr ⟨by decide,rfl⟩,.inr ⟨pIncomplete,rfl⟩⟩
  exact ⟨((joinedIIIAgency.III01 (3 : Nat) q rfl trivial qSeen).2 (4 : Nat) qCause).1 qAdequate,
    ((joinedIIIAgency.III01 (3 : Nat) p rfl trivial pSeen).2 (5 : Nat) pCause).2 pIncomplete⟩

end EthicaClosed.Audit
#print axioms EthicaClosed.Audit.joinedHasFiniteAndExternalTermination
#print axioms EthicaClosed.Audit.joinedPilotDoesNotValidateWholePartIII
#print axioms EthicaClosed.Audit.joinedParallelOrderIsNontrivial

#print axioms EthicaClosed.Audit.joinedHasActionAndPassion
