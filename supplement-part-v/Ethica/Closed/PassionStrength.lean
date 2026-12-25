import Ethica.Closed.FinitePassivity
import Ethica.Closed.AffectionPerception

namespace EthicaClosed
open EthicaPartII

structure PassionStrengthLaws (F : ThroughIIIAgency)
    (K : F.ConstitutionalContext) (A : (F.atConstitution K).AffectionLayer)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) where
  inCase : F.M.Case → F.M.Thing → F.M.Thing → Prop
  contributesToEpisode : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  onlyOwnPowerDetermines : F.M.Case → F.M.Thing → F.M.Thing → Prop
  forceCompared : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  growthCompared : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  persistenceCompared : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  outweighsOwnPower : F.M.Case → F.M.Thing → F.M.Thing → Prop
  stubbornlyAdheres : F.M.Case → F.M.Thing → F.M.Thing → Prop
  bodilyEpisode : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing →
    F.M.Thing → F.M.Operation → Prop
  externalEpisodeHasBodilyContribution :
    ∀ w h e, inCase w h e → L.cannotBeConceivedAloneAt h e →
      ∃ b c o, contributesToEpisode w h e c ∧ c ≠ b ∧ bodilyEpisode w h e b c o
  episodeUsesSameBodilyInteraction :
    ∀ w h e b c o, bodilyEpisode w h e b c o →
      F.N.directMindObject h b ∧ F.N.Body c ∧ A.motion.jointlyDeterminesEffect b c o
  ownEssenceInsufficientForPower :
    ∀ w h e, inCase w h e → F.layer.conatus.SameOperativeProfile h →
      ¬ F.layer.affect.clearFromCauseAlone h e → ¬ onlyOwnPowerDetermines w h e
  twoNaturesDetermineComparisons :
    ∀ w h e b c o i, contributesToEpisode w h e c → bodilyEpisode w h e b c o →
      c ≠ b → F.N.occurrenceRepresentedBy i b o → A.content.ideaInvolvesBodyNature i b →
      A.content.ideaInvolvesBodyNature i c →
      forceCompared w h e c ∧ growthCompared w h e c ∧ persistenceCompared w h e c
  strongerCauseCanOccurInEpisode :
    ∀ h c, F.N.human h → V.eligibleSingular c → P.stronger h c →
      ∃ w e b o, F.M.isCase w ∧ inCase w h e ∧ F.layer.affect.Suffers h e ∧
        contributesToEpisode w h e c ∧ c ≠ b ∧ bodilyEpisode w h e b c o
  strongerCauseTransfersToPassion :
    ∀ w h e c, contributesToEpisode w h e c → forceCompared w h e c →
      P.stronger h c → outweighsOwnPower w h e
  greatPersistenceCanHoldPassion :
    ∀ w h e c, contributesToEpisode w h e c → persistenceCompared w h e c →
      outweighsOwnPower w h e → stubbornlyAdheres w h e

namespace ThroughIIIAgency
variable (F : ThroughIIIAgency) (K : F.ConstitutionalContext)
    (A : (F.atConstitution K).AffectionLayer)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) (B : PassionStrengthLaws F K A V P L)

theorem IV05FromCause (w : F.M.Case) (h e g b c : F.M.Thing) (o : F.M.Operation)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (god : F.M.God g)
    (atCase : B.inCase w h e) (passive : F.layer.affect.Suffers h e)
    (contributes : B.contributesToEpisode w h e c) (externalBody : c ≠ b) (body : B.bodilyEpisode w h e b c o) :
    ¬ B.onlyOwnPowerDetermines w h e ∧
      B.forceCompared w h e c ∧ B.growthCompared w h e c ∧ B.persistenceCompared w h e c := by
  obtain ⟨own,external,joint⟩ := B.episodeUsesSameBodilyInteraction w h e b c o body
  obtain ⟨i,seen,_,_,_,selfScope,externalScope⟩ :=
    (F.atConstitution K).II16Perceived A h g b c human finite.1 god own external o joint
  exact ⟨B.ownEssenceInsufficientForPower w h e atCase (F.layer.III07 h finite).1 passive.2.2,
    B.twoNaturesDetermineComparisons w h e b c o i contributes body externalBody seen selfScope externalScope⟩

theorem IV05 (w : F.M.Case) (h e g : F.M.Thing) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g)
    (atCase : B.inCase w h e) (passive : F.layer.affect.Suffers h e) :
    ¬ B.onlyOwnPowerDetermines w h e ∧
      ∃ c, B.contributesToEpisode w h e c ∧
        B.forceCompared w h e c ∧ B.growthCompared w h e c ∧ B.persistenceCompared w h e c := by
  obtain ⟨b,c,o,contributes,other,body⟩ :=
    B.externalEpisodeHasBodilyContribution w h e atCase (F.IV02 L h e human passive).2.2
  obtain ⟨notOwn,powers⟩ := F.IV05FromCause K A V P L B w h e g b c o human finite god atCase passive contributes other body
  exact ⟨notOwn,c,contributes,powers⟩

theorem IV06WithCause (h g : F.M.Thing) (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (god : F.M.God g) (singular : V.eligibleSingular h) :
    ∃ w e c, F.M.isCase w ∧ B.inCase w h e ∧ F.layer.affect.Suffers h e ∧
      B.contributesToEpisode w h e c ∧ B.forceCompared w h e c ∧ B.growthCompared w h e c ∧
      B.outweighsOwnPower w h e ∧ B.stubbornlyAdheres w h e := by
  obtain ⟨c,chosen,_,stronger,_⟩ := (F.IV03 V P h singular).1
  obtain ⟨w,e,b,o,admissible,atCase,passive,cont,other,body⟩ :=
    B.strongerCauseCanOccurInEpisode h c human chosen stronger
  obtain ⟨_,force,growth,persist⟩ := F.IV05FromCause K A V P L B w h e g b c o human finite god atCase passive cont other body
  have exceeds := B.strongerCauseTransfersToPassion w h e c cont force stronger
  exact ⟨w,e,c,admissible,atCase,passive,cont,force,growth,exceeds,
    B.greatPersistenceCanHoldPassion w h e c cont persist exceeds⟩

theorem IV06 (h g : F.M.Thing) (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (god : F.M.God g) (singular : V.eligibleSingular h) :
    ∃ w e, F.M.isCase w ∧ B.inCase w h e ∧ F.layer.affect.Suffers h e ∧
      B.outweighsOwnPower w h e ∧ B.stubbornlyAdheres w h e := by
  obtain ⟨w,e,_,admissible,atCase,passive,_,_,_,more,holds⟩ :=
    F.IV06WithCause K A V P L B h g human finite god singular
  exact ⟨w,e,admissible,atCase,passive,more,holds⟩

end ThroughIIIAgency
end EthicaClosed
