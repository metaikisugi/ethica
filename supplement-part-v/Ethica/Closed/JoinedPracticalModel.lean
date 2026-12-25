import Ethica.Closed.JoinedPersistenceModel
import Ethica.Closed.PracticalAgency

namespace EthicaClosed.Audit
open EthicaPartI.Audit EthicaPartII.Audit

def pilotEvaluation : EthicaPartIV.Vocabulary pilotAffect where
  usefulTo h e := pilotAffect.Acts h e
  certainlyKnowsUseful h e := pilotAffect.Acts h e
  blocksHaving _ _ _ := False
  certainlyKnowsObstruction _ _ _ := False
  byEssenceEntailsExistence := taggedBase.essenceInvolvesExistence
  byEssenceExcludesExistence _ := False
  knowsCausesSettleProduction _ := False
  pullsToward _ _ _ := False
  incompatibleEnds _ _ := False
  temporalAspect _ _ _ _ := False
  appetiteForEnd _ _ := False
  explicableThroughOwnLaws := pilotAffect.Acts
  eligibleSingular x := Nat.le 3 x
  powerRank x := x

def pilotPractical : EthicaPartIV.PracticalEssence pilotEvaluation pilotPersistence where
  judgedGood h e := pilotAffect.Acts h e
  judgedBad _ _ := False
  seeksByOwnLaws h e _ := pilotAffect.Acts h e
  avoidsByOwnLaws _ _ _ := False
  desiresLivingWell := taggedEpisode.human
  desiresActualLife := taggedEpisode.human
  priorInConception _ _ _ := False
  properUtilityBasis h e := taggedEpisode.human h ∧ pilotAffect.Acts h e
  reasonDirects := pilotAffect.Acts
  livedThroughOwnPower := pilotAffect.Acts
  preservesThroughOwnPower h e := pilotAffect.Acts h e ∧ pilotPersistence.effectOfPersistence h e
  preservativeCapacity x := x
  virtueDegree x := x
  neglectsPreservation x := x = Nat.zero
  impotentInPreservation x := x = Nat.zero

theorem pilotPracticalLaws : EthicaPartIV.PracticalBridges
    pilotEvaluation pilotPersistence pilotPractical where
  b20VirtueOrderPreservesCapacityOrder _ _ less := less
  b20NeglectShowsImpotence _ neg := neg
  b21DesiringWellExpressesActualEssence := by
    intro h desire
    change h = (3 : Nat) at desire
    subst h
    exact ⟨(4 : Nat),.inr ⟨by decide,rfl⟩⟩
  b21SameEndInPersistentEffort _ _ desire _ := desire
  b22EssenceCannotPrecedeItself _ _ impossible := impossible
  b22VirtueUsesThisEssence _ _ virtue := virtue.2.1
  b22PriorityWouldTransferToSameEssence _ _ _ _ _ impossible := impossible
  b22cVirtueIsAnInstanceOfLivingWell _ _ virtue := virtue.1
  b22cLivingDesireSuppliesUtilityBasis _ _ virtue life := ⟨life,virtue.2.2⟩
  b23PartialEffectNotThroughOwnLaws h e passive act :=
    pilotAffect.actionAndPassionCannotBeSameEffectInSameScope h e act passive
  b23AdequateAgencySatisfiesOwnLaws _ _ act := ⟨act.1,act⟩
  b24VirtueGivesAgency _ _ virtue := virtue.2.2
  b24AdequateProximateOriginIsRational _ _ _ act := act
  b24ThisAgencyCountsAsLivingAndPreservation _ _ virtue := ⟨virtue.2.2,virtue.2.2,virtue.2.1⟩
  b24RationalOriginSufficesForThisEffect _ _ rational := rational

def joinedIVAgency : ThroughIVAgency where
  toThroughIVVirtue :=
    ⟨joinedIIIPersistence,pilotEvaluation,pilotPractical,pilotPracticalLaws⟩
  agency := pilotScopedAgency
  individuals := taggedHumanEssence
  constitution := taggedMindConstitution
  mentalPart := taggedMindPart

/-- The same person has an act satisfying the four rational-practical
conditions and a passion that fails the definition of acting from
virtue. This is not a model of every Part IV bridge. -/
theorem joinedHasVirtueAndNonVirtuousPassion :
    pilotEvaluation.VirtuousPower (3 : Nat) (4 : Nat) ∧
    pilotPractical.properUtilityBasis (3 : Nat) (4 : Nat) ∧
    pilotAffect.Suffers (3 : Nat) (5 : Nat) ∧
    ¬ pilotEvaluation.VirtuousPower (3 : Nat) (5 : Nat) := by
  obtain ⟨act,passive⟩ := joinedHasActionAndPassion
  have virtue : pilotEvaluation.VirtuousPower (3 : Nat) (4 : Nat) := ⟨rfl,act.1,act⟩
  have practical := (joinedIVAgency.V.IV24 (3 : Nat) (4 : Nat) (taggedFinite 3 (by decide)) rfl).mp virtue
  exact ⟨virtue,practical.2.2.2,passive,fun bad =>
    pilotPracticalLaws.b23PartialEffectNotThroughOwnLaws (3 : Nat) (5 : Nat) passive bad.2.2⟩

theorem sameMindSatisfiesBothPracticalIdeaCases :
    pilotPractical.reasonDirects (3 : Nat) (4 : Nat) ∧
    pilotPractical.preservesThroughOwnPower (3 : Nat) (4 : Nat) ∧
    ¬ pilotEvaluation.VirtuousPower (3 : Nat) (5 : Nat) := by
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
  have qResult := (joinedIVAgency.IV24FromIdea (3 : Nat) (4 : Nat) q rfl
    (taggedFinite 3 (by decide)) qSeen qCause).mp qAdequate
  have pResult := (joinedIVAgency.IV23 (3 : Nat) (5 : Nat) p rfl trivial pSeen pCause).1 pIncomplete
  exact ⟨qResult.1,qResult.2.2.1,pResult⟩

end EthicaClosed.Audit
#print axioms EthicaClosed.Audit.joinedHasVirtueAndNonVirtuousPassion
#print axioms EthicaClosed.Audit.sameMindSatisfiesBothPracticalIdeaCases
