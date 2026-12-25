import Ethica.Closed.HostileAim

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
  (Q : PracticalIntent F A P R) (W : EthicaPartIV.Vocabulary F.affect)
  (H : HostileAimLaws F A P R Q W)

structure GenerousReplyLaws where
  guidedInThisReply : F.M.Thing → F.M.Thing → F.M.Time → Prop
  recognizesHostileAspect : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  aimsToAvoidReciprocalHatred : F.M.Thing → F.M.Thing → F.M.Time → Prop
  generousAlternativeAvailable : F.M.Thing → F.M.Thing → F.M.Time → Prop
  strivesForGenerosity : F.M.Thing → F.M.Thing → F.M.Time → Prop
  distinguishesBadAspectAndAvoidsRetaliation :
    ∀ h k a t, guidedInThisReply h k t → recognizesHostileAspect h k a t →
      ¬ H.goodInItsHostileAspect k a t → aimsToAvoidReciprocalHatred h k t
  availableGenerosityOffersRationalResponse :
    ∀ h k t, guidedInThisReply h k t → aimsToAvoidReciprocalHatred h k t →
      generousAlternativeAvailable h k t → strivesForGenerosity h k t

theorem IV46 (J : GenerousReplyLaws F A P R Q W H)
    (h k a : F.M.Thing) (t : F.M.Time) (target : F.N.human h)
    (hostility : H.relatedToHatred k h a t) (direction : Q.aimsToRemove k h t)
    (reasoned : J.guidedInThisReply h k t) (seen : J.recognizesHostileAspect h k a t)
    (available : J.generousAlternativeAvailable h k t) :
    J.aimsToAvoidReciprocalHatred h k t ∧ J.strivesForGenerosity h k t := by
  have disqualified := F.IV45c1 A P R Q W H k h a t target hostility direction
  have avoids := J.distinguishesBadAspectAndAvoidsRetaliation h k a t reasoned seen disqualified
  exact ⟨avoids,J.availableGenerosityOffersRationalResponse h k t reasoned avoids available⟩

/-- A sufficient counter-response and a later joy must be supplied
at the same conflict. The preceding practical conclusion is not
a proof that either the strength or the joy is realized. -/
structure GenerousReliefLaws (O : OppositionOfAffects F Nat) where
  endingInfluenceExcludesAlignedSadness :
    ∀ k h old before after, O.endsPriorInfluence k h old before → F.N.timeNoLater before after →
      before ≠ after → ¬ F.AffectiveOrientation A E D k h after .sadness

/-- An aligned later relief record is stronger than a positive
orientation: at this same target the earlier sadness is absent
at the later date. No efficacy is inferred from intent. -/
def AlignedRelief (k h : F.M.Thing) (before after : F.M.Time) : Prop :=
  F.N.timeNoLater before after ∧ before ≠ after ∧
  F.AffectiveOrientation A E D k h before .sadness ∧
  ¬ F.AffectiveOrientation A E D k h after .sadness ∧
  F.AffectiveOrientation A E D k h after .joy

theorem IV46LaterJoyAfterCessation
    (h k fresh : F.M.Thing) (before after : F.M.Time)
    (earlier : F.N.timeNoLater before after) (different : before ≠ after)
    (sadness : F.AffectiveOrientation A E D k h before .sadness)
    (ceased : ¬ F.AffectiveOrientation A E D k h after .sadness)
    (freshJoy : F.Felt A E D k fresh after .joy)
    (source : E.attributesExternally k h fresh after) :
    F.AlignedRelief A E D k h before after := by
  have change := F.III44SameObject A E D k h fresh before after earlier different sadness ceased freshJoy source
  exact ⟨earlier,different,sadness,change.2.1,change.2.2.1⟩

theorem IV46Relief (O : OppositionOfAffects F Nat) (J : GenerousReliefLaws F A E D O)
    (h k old fresh : F.M.Thing) (before after : F.M.Time)
    (impact effort : Nat → Nat)
    (impactStrict : ∀ a b, a < b → impact a < impact b)
    (effortStrict : ∀ a b, a < b → effort a < effort b)
    (still : O.influencePersists k h old before) (earlier : F.N.timeNoLater before after)
    (different : before ≠ after)
    (sadness : F.AffectiveOrientation A E D k h before .sadness)
    (freshJoy : F.Felt A E D k fresh after .joy)
    (source : E.attributesExternally k h fresh after)
    (opp favorable : Nat)
    (sameConflict : O.effortsForSameConflict k h old before (effort (impact opp)) (effort (impact favorable)))
    (higher : opp < favorable) :
    O.endsPriorInfluence k h old before ∧
      ¬ F.AffectiveOrientation A E D k h after .sadness ∧
      F.AffectiveOrientation A E D k h after .joy := by
  have ends := F.III43Suppressed O k h old before impact effort impactStrict effortStrict still sameConflict higher
  have ceased := J.endingInfluenceExcludesAlignedSadness k h old before after ends earlier different
  have relief := F.IV46LaterJoyAfterCessation A E D h k fresh before after earlier different sadness ceased freshJoy source
  exact ⟨ends,relief.2.2.2.1,relief.2.2.2.2⟩

end EthicaClosed.ThroughIIIEmbodied
