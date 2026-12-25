import Ethica.Closed.ExcessiveLoveDesire

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
  (V : ImaginedFates F A E D P R) (Q : PracticalIntent F A P R)
  (W : EthicaPartIV.Vocabulary F.affect)

structure HostileAimLaws where
  obstructionIntended : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  goodAsHatred : F.M.Thing → F.M.Thing → F.M.Time → Prop
  relatedToHatred : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  goodInItsHostileAspect : F.M.Thing → F.M.Thing → F.M.Time → Prop
  desiredFromHatred : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  civicMember : F.M.Thing → F.M.Thing → Prop
  prohibitedByCivicRule : F.M.Thing → F.M.Thing → Prop
  dishonorable : F.M.Thing → F.M.Thing → Prop
  unjustThere : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  tendencyAimsAtObstructionOfSameHuman :
    ∀ h k t, F.N.human k → Q.aimsToRemove h k t → ∃ e, obstructionIntended h k e t
  intendedObstructionWouldBeBadForTarget :
    ∀ h k e t, F.N.human k → obstructionIntended h k e t → W.Bad k e
  hostileAimIsNotGoodAsHatred :
    ∀ h k e t, obstructionIntended h k e t → W.Bad k e → ¬ goodAsHatred h k t
  relatedAffectPreservesSameAim :
    ∀ h k a e t, relatedToHatred h k a t → obstructionIntended h k e t →
      ¬ goodAsHatred h k t → ¬ goodInItsHostileAspect h a t
  fromHatredTargetsTheSameObstruction :
    ∀ h k a e t, desiredFromHatred h k a t → obstructionIntended h k e t → obstructionIntended h k a t
  badAimFromHatredIsDishonorable :
    ∀ h k a t, desiredFromHatred h k a t → obstructionIntended h k a t → W.Bad k a → dishonorable h a
  civilProhibitionMakesTheSameAimUnjust :
    ∀ c h k a t, civicMember c h → desiredFromHatred h k a t → obstructionIntended h k a t →
      prohibitedByCivicRule c a → unjustThere c h a

theorem IV45FromAim (J : HostileAimLaws F A P R Q W)
    (h k : F.M.Thing) (t : F.M.Time) (hk : F.N.human k)
    (towardRemoval : Q.aimsToRemove h k t) :
    (∃ e, J.obstructionIntended h k e t ∧ W.Bad k e) ∧ ¬ J.goodAsHatred h k t := by
  obtain ⟨e,aim⟩ := J.tendencyAimsAtObstructionOfSameHuman h k t hk towardRemoval
  have bad := J.intendedObstructionWouldBeBadForTarget h k e t hk aim
  exact ⟨⟨e,aim,bad⟩,J.hostileAimIsNotGoodAsHatred h k e t aim bad⟩

theorem IV45 (J : HostileAimLaws F A P R Q W)
    (h g b k x z : F.M.Thing) (o oz : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (targetHuman : F.N.human k)
    (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body k) (outcomeBody : F.N.Body z)
    (affects : A.imagination.affectAt b k o t) (unblocked : ¬ A.imagination.blocksPresence h k t)
    (outcomeAffects : A.imagination.affectAt b z oz t) (outcomeOpen : ¬ A.imagination.blocksPresence h z t)
    (hate : F.AffectiveOrientation A E D h k t .sadness) (loss : V.destroyedImage .exclude h k x t)
    (source : E.attributesExternally h z x t) (outcome : Q.removalOutcome h z k t) :
    (∃ e, J.obstructionIntended h k e t ∧ W.Bad k e) ∧ ¬ J.goodAsHatred h k t :=
  F.IV45FromAim A P R Q W J h k t targetHuman
    (F.III28Remove A E D P R V Q h g b k x z o oz t human finite hg own body outcomeBody
      affects unblocked outcomeAffects outcomeOpen hate loss source outcome)

theorem IV45c1 (J : HostileAimLaws F A P R Q W)
    (h k a : F.M.Thing) (t : F.M.Time) (hk : F.N.human k)
    (related : J.relatedToHatred h k a t) (towardRemoval : Q.aimsToRemove h k t) :
    ¬ J.goodInItsHostileAspect h a t := by
  obtain ⟨⟨e,aim,_⟩,notGood⟩ := F.IV45FromAim A P R Q W J h k t hk towardRemoval
  exact J.relatedAffectPreservesSameAim h k a e t related aim notGood

/-- A civic judgment concerns this same specified aim, and
requires a rule for that aim in this particular community.
No realized action is a conclusion of this implication. -/
theorem IV45c2AtNamedObstruction (J : HostileAimLaws F A P R Q W)
    (h k a : F.M.Thing) (t : F.M.Time) (hk : F.N.human k)
    (fromHatred : J.desiredFromHatred h k a t)
    (intends : J.obstructionIntended h k a t) :
    J.dishonorable h a ∧
      ∀ c, J.civicMember c h → J.prohibitedByCivicRule c a → J.unjustThere c h a :=
  ⟨J.badAimFromHatredIsDishonorable h k a t fromHatred intends
      (J.intendedObstructionWouldBeBadForTarget h k a t hk intends),
    fun c member forbids => J.civilProhibitionMakesTheSameAimUnjust c h k a t member fromHatred intends forbids⟩

theorem IV45c2 (J : HostileAimLaws F A P R Q W)
    (h k a : F.M.Thing) (t : F.M.Time) (hk : F.N.human k)
    (fromHate : J.desiredFromHatred h k a t) (towardRemoval : Q.aimsToRemove h k t) :
    J.dishonorable h a ∧ ∀ c, J.civicMember c h → J.prohibitedByCivicRule c a → J.unjustThere c h a := by
  obtain ⟨⟨e,aim,_⟩,_⟩ := F.IV45FromAim A P R Q W J h k t hk towardRemoval
  have desiredAim := J.fromHatredTargetsTheSameObstruction h k a e t fromHate aim
  exact F.IV45c2AtNamedObstruction A P R Q W J h k a t hk fromHate desiredAim

end EthicaClosed.ThroughIIIEmbodied
