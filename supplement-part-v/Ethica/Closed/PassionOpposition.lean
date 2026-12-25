import Ethica.Closed.OperativeCommonAttribute
import Ethica.Closed.PassiveDisagreement
import Ethica.Closed.ComparativeDesire
import Ethica.PartIV.SocialAgreement

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV

variable (F : ThroughIIIEmbodied) (G : ScopedAgencyLaws F.affect)
  (W : EthicaPartIV.Vocabulary F.affect) (J : PracticalEssence W F.conatus)
  (P : PracticalBridges W F.conatus J)

def asPracticalAgency : ThroughIVAgency :=
  ⟨⟨F.persistence,W,J,P⟩,G,F.C.humanOrigin,F.C.constitution,F.C.partInIntellect⟩

variable (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (B : EthicaPartIV.Agreement W F.conatus)

structure SimilarityOppositionLaws where
  samePassiveEpisode : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  associatedSadnessCanBeThisHarm :
    ∀ h k p z t o, F.N.human h → F.N.human k → h ≠ k →
      F.Felt A E D h z t .sadness → E.attributesExternally h k z t → samePassiveEpisode h z p t →
      F.affect.Suffers h p → B.atRespect h k o → B.badAt h k o

theorem IV34BySimilarity (L : SimilarityOppositionLaws F W A E D B)
    (S : ThroughIVAgency.SharedUsefulnessLaws (F.asPracticalAgency G W J P) B)
    (h k e f y p : F.M.Thing) (t : F.M.Time) (o : F.M.Operation)
    (humanH : F.N.human h) (humanK : F.N.human k) (distinct : h ≠ k)
    (passive : F.affect.Suffers h p) (scope : B.atRespect h k o)
    (association : D.elicited h e y t) (featureSource : E.cue e f) (featureTarget : E.cue k f)
    (picture : ImaginesAt A.humanBody A.imagination h k t)
    (sad : D.contribution h y t = .sadness) (notCause : ¬ E.efficientSource f y)
    (same : ∀ z, F.Felt A E D h z t .sadness → E.attributesExternally h k z t → L.samePassiveEpisode h z p t) :
    F.AffectiveOrientation A E D h k t .sadness ∧ B.oppositeAt h k o := by
  have direction := (F.III16 A E D h e k f y t .sadness association featureSource featureTarget picture sad notCause).1
  obtain ⟨z,felt,attributed⟩ := direction
  have harm := L.associatedSadnessCanBeThisHarm h k p z t o humanH humanK distinct
    felt attributed (same z felt attributed) passive scope
  exact ⟨⟨z,felt,attributed⟩,((F.asPracticalAgency G W J P).IV30 B S h k o).2 harm⟩

theorem IV34s (S : ThroughIVAgency.SharedUsefulnessLaws (F.asPracticalAgency G W J P) B)
    (L : EthicaPartIV.SocialAgreement W F.conatus B)
    (h k x p : F.M.Thing) (shared scarce : F.M.Operation)
    (pass : F.affect.Suffers h p) (about : L.passionAbout h p x)
    (lh : L.loves h x) (lk : L.loves k x) (has : L.hasPossession k x) (loss : L.perceivesLoss h x)
    (together : L.lovesInCommon h k x shared) :
    ¬ B.badAt h k shared ∧ B.oppositeAt h k scarce := by
  let H := F.asPracticalAgency G W J P
  exact ⟨(H.IV30 B S h k shared).1 (L.b34SharedLoveDifferentFromPossession h k x shared together),
    (H.IV30 B S h k scarce).2 (L.b34PossessionAndLossFixTheOpposingRespect h k x p scarce lh lk has loss pass about)⟩

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed.ThroughIVAgency

variable (F : ThroughIVAgency)

/-- A bodily route for reciprocal opposition: each person's own
body bears a destructive relation to the other's own body at a
specified, realized operation. Not a definition of all opposition. -/
structure ReciprocalDestructiveEpisodes (h k b c : F.M.Thing)
    (o p : F.M.Operation) : Prop where
  towardH : F.DestructiveBodilyEpisode h b c o
  towardK : F.DestructiveBodilyEpisode k c b p

theorem IV34ContrarietyAtBothDestructiveEpisodes
    (h k b c : F.M.Thing) (o p : F.M.Operation)
    (actualB : F.M.Exists b) (actualC : F.M.Exists c)
    (episodes : F.ReciprocalDestructiveEpisodes h k b c o p) :
    F.V.effort.Contraries c b ∧ F.V.effort.Contraries b c :=
  ⟨(F.IV30DestructiveBodyEpisode h b c o actualB episodes.towardH).2,
   (F.IV30DestructiveBodyEpisode k c b p actualC episodes.towardK).2⟩

end EthicaClosed.ThroughIVAgency
