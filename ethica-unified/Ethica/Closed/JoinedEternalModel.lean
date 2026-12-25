import Ethica.Closed.JoinedPracticalModel
import Ethica.Closed.EternalMind
import Ethica.Closed.PracticalIndependence
import Ethica.Closed.EternalKnowledge

namespace EthicaClosed.Audit
open EthicaPartI.Audit EthicaPartII.Audit

def pilotEternalAspect : EthicaPartV.EternalAspect taggedEpisode where
  necessityAspectOf i b := taggedBase.ideatum i = .essence b
  eternallyConceived i := ∃ b, taggedBase.ideatum i = .essence b
  contributesToMindEssence i h :=
    ∃ b, taggedEpisode.directMindObject h b ∧ taggedBase.ideatum i = .essence b
  mentallyLastsAt h t := taggedBase.existsAtTime false t h
  personalMemoryAt h t := taggedBase.existsAtTime false t h
  b22ProjectBodilyEssenceFromWhole := by
    intro g b whole hg _ _ _ _ _
    exact ⟨Sum.inr b,rfl,.inr ⟨(by change Nat.succ (Nat.add b 99) ≠ 0; exact Nat.succ_ne_zero _),hg.1.1⟩,rfl,⟨b,rfl⟩⟩
  b23SameDirectBodySuppliesEssentialAspect _ b _ direct tag _ := ⟨b,direct,tag⟩

/-- The eternal-essence branch and IV's model use the very same
practical, persistence and Part II foundations. -/
def joinedVEternal : ThroughVEternal where
  toThroughIVVirtue := joinedIVAgency.toThroughIVVirtue
  eternal := pilotEternalAspect
  eternalEssenceInPower _ _ _ hg _ _ _ _ := hg.1.1
  humanOrigin := taggedHumanEssence
  mindOrigin := taggedMindConstitution
  mindPart := taggedMindPart
  finiteIdeas := taggedFiniteIdeas
  occurrence := taggedOccurrences
  mindBody := taggedMindBody

/-- One common interpretation has a virtuous act, a real body without
late duration, and a necessarily available eternal idea of that
very body's essence. The idea is not a later recollection. -/
theorem joinedHasVirtueAndEternalBodilyIdea :
    pilotEvaluation.VirtuousPower (3 : Nat) (4 : Nat) ∧
    ¬ pilotEternalAspect.personalMemoryAt (3 : Nat) true ∧
    ¬ taggedBase.existsAtTime false true (4 : Nat) ∧
    (∃ i, taggedBase.ideatum i = .essence (4 : Nat) ∧
      pilotEternalAspect.eternallyConceived i ∧ pilotEternalAspect.contributesToMindEssence i (3 : Nat) ∧
      taggedBase.ExistsNecessarily (taggedEpisode.ideaMode i)) := by
  obtain ⟨b,i,direct,tag,aspect,eternal,contributes,necessary⟩ :=
    joinedVEternal.V23 (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have eq : b = (4 : Nat) := direct.2
  exact ⟨joinedHasVirtueAndNonVirtuousPassion.1,
    (by change ¬ ((3 : Nat) < 3 ∨ true = false); decide),
    (by change ¬ ((4 : Nat) < 3 ∨ true = false); decide),⟨i,eq ▸ tag,eternal,contributes,necessary⟩⟩

/-- The first coordinate changes epistemic assurance. The second says
whether that context actually makes the practical evidence available. -/
def pilotPracticalContexts : ThroughIVVirtue.PracticalEvidenceContext joinedIVAgency.V where
  Context := Bool × Bool
  knowsEternity c h := c.1 = true ∧ taggedEpisode.human h
  hasUtilityReason c h e := c.2 = true ∧ pilotPractical.properUtilityBasis h e
  givesPriority c h e := c.2 = true ∧ pilotPractical.reasonDirects h e
  prioritizesFromRetainedGround _ _ _ retained reason _ _ _ := ⟨retained.1,reason⟩

/-- The same finite mind and genuinely distinct epistemic contexts
realize V.41's retained-ground route, alongside a context without
access and hence without priority. -/
theorem joinedPracticalPriorityIsIndependentOnMatchedAccess :
    (¬ pilotPracticalContexts.knowsEternity (false,true) (3 : Nat)) ∧
    pilotPracticalContexts.knowsEternity (true,true) (3 : Nat) ∧
    pilotPracticalContexts.givesPriority (false,true) (3 : Nat) (4 : Nat) ∧
    pilotPracticalContexts.givesPriority (true,true) (3 : Nat) (4 : Nat) ∧
    ¬ pilotPracticalContexts.givesPriority (false,false) (3 : Nat) (4 : Nat) := by
  have notKnown : ¬ pilotPracticalContexts.knowsEternity (false,true) (3 : Nat) :=
    fun h => Bool.noConfusion h.1
  have known : pilotPracticalContexts.knowsEternity (true,true) (3 : Nat) := ⟨rfl,rfl⟩
  have basis := joinedHasVirtueAndNonVirtuousPassion.2.1
  obtain ⟨_,_,_,before,after⟩ := joinedIVAgency.V.V41FromRetainedGrounds pilotPracticalContexts
    (3 : Nat) (4 : Nat) rfl (taggedFinite 3 (by decide))
    joinedHasVirtueAndNonVirtuousPassion.1 (false,true) (true,true) notKnown known
    ⟨rfl,basis⟩ ⟨rfl,basis⟩
  exact ⟨notKnown,known,before,after,fun no => Bool.noConfusion no.1⟩

/-- The problem in the joined model is a concrete reused coordinate:
4 denotes both this actual body and a mode counted as love. Relabeling
the two attributes alone cannot repair this while keeping both facts. -/
theorem joinedBodyCoordinateBlocksAttributeSeparation :
    taggedEpisode.Body (4 : Nat) ∧ taggedBase.Exists (4 : Nat) ∧
      taggedBase.ActOfThought (4 : Nat) ∧
      ¬ Nonempty (EthicaPartIII.AttrDeterminationBridges taggedEpisode) := by
  have actual : taggedBase.Exists (4 : Nat) := trivial
  have love : taggedBase.ActOfThought (4 : Nat) := .inr (.inr (.inr rfl))
  exact ⟨taggedBody,actual,love,
    fun ⟨R⟩ => joinedII.actualBodyNotAnActOfThoughtOnThisReading R (4 : Nat) taggedBody actual love⟩

/-- A single non-identity derivation in the actual finite mind.
The candidate feature idea is deliberately not asserted to be the
particular attribute seed selected by V.31. -/
def pilotInsightDerivation : EthicaPartII.DerivationBridges taggedEpisode where
  followsInMind ps q h := ps = [(Sum.inl 13 : IdeaCoordinate)] ∧ q = (Sum.inr 4 : IdeaCoordinate) ∧ h = (3 : Nat)
  followsQuaMind ps q h := ps = [(Sum.inl 13 : IdeaCoordinate)] ∧ q = (Sum.inr 4 : IdeaCoordinate) ∧ h = (3 : Nat)
  b40ScopedDerivation _ _ _ h _ := h
  b40ConclusionRemainsInMind _ _ _ h := ⟨.inr (.inr h.2.1),h.2.2⟩
  b40IntrinsicMarksPreserved _ _ _ h _ _ _ :=
    .inl (fun wrong => Sum.noConfusion (h.2.1.symm.trans wrong))

def pilotAspectRecognition : EthicaPartV.AspectKnowledge pilotEternalAspect where
  understandsThingUnderEternity h x i := h = (3 : Nat) ∧
    ((x = (3 : Nat) ∧ i = (Sum.inl 3 : IdeaCoordinate)) ∨
      (x = (4 : Nat) ∧ i = (Sum.inr 4 : IdeaCoordinate)))
  throughBodilyDuration _ _ _ := False
  throughBodilyEssence h x i := h = (3 : Nat) ∧
    ((x = (3 : Nat) ∧ i = (Sum.inl 3 : IdeaCoordinate)) ∨
      (x = (4 : Nat) ∧ i = (Sum.inr 4 : IdeaCoordinate)))
  knowsGodThrough h g i := h = (3 : Nat) ∧ g = (0 : Nat) ∧
    (i = (Sum.inl 3 : IdeaCoordinate) ∨ i = (Sum.inr 4 : IdeaCoordinate))
  knowsInGodAndThrough h g i := h = (3 : Nat) ∧ g = (0 : Nat) ∧
    (i = (Sum.inl 3 : IdeaCoordinate) ∨ i = (Sum.inr 4 : IdeaCoordinate))
  b29TemporalGroundAloneCannotExplainThisNecessity _ _ _ _ no := no
  b29ExhaustiveConstitutiveRoutes _ _ _ _ _ see _ _ _ _ := .inr see
  b30RecognizingDivineDependenceInSameIdea h _ g i _ hg _ body _ _ _ _ := by
    have limited : h = (3 : Nat) ∧ g = (0 : Nat) ∧
        (i = (Sum.inl 3 : IdeaCoordinate) ∨ i = (Sum.inr 4 : IdeaCoordinate)) :=
      ⟨body.1,hg.1.1,body.2.elim (fun a => Or.inl a.2) (fun a => Or.inr a.2)⟩
    exact ⟨limited,limited⟩

def joinedVEternalUnderstanding : ThroughVEternalKnowledge where
  toThroughVEternal := joinedVEternal
  aspectKnowledge := pilotAspectRecognition
  derivation := pilotInsightDerivation

/-- V.30 and II.40 are exercised in the same nontrivial interpretation
with two different idea tokens. This tests necessary precursor facts
for V.42, not the unbuilt attribute-seed and realizable-joy fields. -/
theorem joinedRecognizesEternalDependenceAndDerivesActualIdea :
    pilotAspectRecognition.knowsGodThrough (3 : Nat) (0 : Nat) (Sum.inr 4) ∧
    pilotInsightDerivation.followsInMind [Sum.inl 13] (Sum.inr 4) (3 : Nat) ∧
    taggedEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inr 4) ∧
    taggedEpisode.AdequateIdea (Sum.inr 4) ∧
    ¬ pilotInsightDerivation.followsInMind [Sum.inl 3] (Sum.inr 4) (3 : Nat) := by
  obtain ⟨g,hg,known,_⟩ := joinedVEternalUnderstanding.V30 (3 : Nat) (4 : Nat)
    (Sum.inr 4) (Sum.inl 3) rfl trivial ⟨rfl,rfl⟩
    ⟨rfl,.inl ⟨rfl,rfl⟩⟩ ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  have derives : pilotInsightDerivation.followsInMind [Sum.inl 13] (Sum.inr 4) (3 : Nat) :=
    ⟨rfl,rfl,rfl⟩
  have premises : ∀ p ∈ [Sum.inl (13 : Nat)], taggedEpisode.perceivesOccurrenceIdea (3 : Nat) p ∧
      taggedEpisode.AdequateIdea p := by
    intro p member
    have hp : p = (Sum.inl 13 : IdeaCoordinate) := by simpa using member
    subst p
    refine ⟨⟨.inr (.inl rfl),rfl⟩,?_⟩
    intro mark _
    exact .inl (by decide : (Sum.inl 13 : IdeaCoordinate) ≠ Sum.inl 3)
  have both := joinedVEternal.constitutionLayer.II40 pilotInsightDerivation
    (3 : Nat) [Sum.inl 13] (Sum.inr 4) rfl trivial derives premises
  have missing : ¬ pilotInsightDerivation.followsInMind [Sum.inl 3] (Sum.inr 4) (3 : Nat) :=
    fun falseDerivation => (by decide : [(Sum.inl 3 : IdeaCoordinate)] ≠ [Sum.inl 13]) falseDerivation.1
  exact ⟨hg.1.1 ▸ known,derives,both.1,both.2,missing⟩

end EthicaClosed.Audit
#print axioms EthicaClosed.Audit.joinedHasVirtueAndEternalBodilyIdea

#print axioms EthicaClosed.Audit.joinedPracticalPriorityIsIndependentOnMatchedAccess

#print axioms EthicaClosed.Audit.joinedBodyCoordinateBlocksAttributeSeparation

#print axioms EthicaClosed.Audit.joinedRecognizesEternalDependenceAndDerivesActualIdea
