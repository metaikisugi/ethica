import Ethica.Closed.EvaluativeRestraint

namespace EthicaClosed
open EthicaPartII

structure CompetingDesireLaws (F : ThroughIIIAgency)
    (K : F.ConstitutionalContext) (A : (F.atConstitution K).AffectionLayer)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) (B : PassionStrengthLaws F K A V P L)
    (Q : ConsciousEvaluationLaws F V) where
  fromConsciousEvaluation : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Operation → F.M.Idea → F.M.Idea → F.M.Thing → Prop
  fromPassiveAffect : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  fromOwnPowerAlone : F.M.Thing → F.M.Thing → Prop
  strongerDesire : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  opposesDesire : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  restrainedBy : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  extinguishedBy : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  evaluationYieldsDesireOfAdequateOrigin :
    ∀ h e b o i k, Q.concerns h e b o → F.N.occurrenceRepresentedBy i b o →
      F.M.isTrueIdea k → Q.consciouslyUptakes h i k → (Q.joyAs h b o i ∨ Q.sadnessAs h b o i) →
      F.N.perceivesOccurrenceIdea h k → F.N.AdequateIdea k →
      ∃ d, fromConsciousEvaluation h e b o i k d ∧ F.agency.causedThroughIdea h k d
  activeDesireExplainedByOwnPower :
    ∀ h e b o i k d, fromConsciousEvaluation h e b o i k d →
      F.layer.affect.Acts h d → F.layer.conatus.SameOperativeProfile h → fromOwnPowerAlone h d
  strongerPassionCanYieldAnOpposedDesire :
    ∀ w h p d c, F.M.isCase w → B.inCase w h p → F.layer.affect.Suffers h p →
      B.contributesToEpisode w h p c → B.forceCompared w h p c → B.growthCompared w h p c →
      B.outweighsOwnPower w h p → fromOwnPowerAlone h d →
      ∃ q, fromPassiveAffect w h p q ∧ opposesDesire w h q d ∧ strongerDesire w h q d
  opposedStrongerActuallyChecksInThisCase :
    ∀ w h p d q, F.M.isCase w → fromPassiveAffect w h p q →
      opposesDesire w h q d → strongerDesire w h q d →
      restrainedBy w h d q ∨ extinguishedBy w h d q

namespace ThroughIIIAgency
variable (F : ThroughIIIAgency) (K : F.ConstitutionalContext)
    (A : (F.atConstitution K).AffectionLayer)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) (B : PassionStrengthLaws F K A V P L)
    (Q : ConsciousEvaluationLaws F V) (D : CompetingDesireLaws F K A V P L B Q)

theorem IV15 (S : (F.atConstitution K).ReflectionLayer)
    (T : MetaperceptionBridges (F.atConstitution K).N S.links)
    (h g b e : F.M.Thing) (o : F.M.Operation) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g) (own : F.N.directMindObject h b)
    (occurs : F.N.objectOccurrence b o) (subject : Q.concerns h e b o)
    (goodOrBad : V.Good h e ∨ V.Bad h e) (singular : V.eligibleSingular h)
    (knownOrigin : ∀ i k, F.N.occurrenceRepresentedBy i b o →
      F.M.ideatum k = .existence (F.N.ideaMode i) →
      F.M.isTrueIdea k ∧ F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k) :
    ∃ i k d, D.fromConsciousEvaluation h e b o i k d ∧ F.layer.affect.Acts h d ∧
      D.fromOwnPowerAlone h d ∧
      ∃ w p q, F.M.isCase w ∧ D.fromPassiveAffect w h p q ∧
        D.opposesDesire w h q d ∧ D.strongerDesire w h q d ∧
        (D.restrainedBy w h d q ∨ D.extinguishedBy w h d q) := by
  obtain ⟨i,k,rep,tag,good,bad⟩ := F.IV08 K V Q S T h g b e o human finite god own occurs subject
  obtain ⟨truth,seen,adequate⟩ := knownOrigin i k rep tag
  have conscious : Q.consciouslyUptakes h i k ∧ (Q.joyAs h b o i ∨ Q.sadnessAs h b o i) := by
    rcases goodOrBad with ok | notOk
    · obtain ⟨joy,aware,_⟩ := good.mp ok
      exact ⟨aware,.inl joy⟩
    · obtain ⟨sad,aware,_⟩ := bad.mp notOk
      exact ⟨aware,.inr sad⟩
  obtain ⟨d,desire,origin⟩ := D.evaluationYieldsDesireOfAdequateOrigin h e b o i k subject rep truth conscious.1 conscious.2 seen adequate
  have act := ((F.III01 h k human finite.1 seen).2 d origin).1 adequate
  have ownPower := D.activeDesireExplainedByOwnPower h e b o i k d desire act (F.layer.III07 h finite).1
  obtain ⟨w,p,c,admissible,atCase,passive,contrib,force,growth,more,_⟩ :=
    F.IV06WithCause K A V P L B h g human finite god singular
  obtain ⟨q,external,opposed,stronger⟩ :=
    D.strongerPassionCanYieldAnOpposedDesire w h p d c admissible atCase passive contrib force growth more ownPower
  exact ⟨i,k,d,desire,act,ownPower,w,p,q,admissible,external,opposed,stronger,
    D.opposedStrongerActuallyChecksInThisCase w h p d q admissible external opposed stronger⟩

/-- The end sought is not the act that realizes the desire. Avoiding
an obstacle does not identify a second, positively pursued thing. -/
inductive DesireDirection where
  | seek | avoid

structure EvaluativeAimLayer (F : ThroughIIIAgency) where
  directs : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → DesireDirection → Prop
  awareOfDirection : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → DesireDirection → Prop

def EvaluativeAimLayer.DesireAt {F : ThroughIIIAgency} (M : EvaluativeAimLayer F)
    (h d e : F.M.Thing) (t : F.M.Time) (direction : DesireDirection) : Prop :=
  M.directs h d e t direction ∧ M.awareOfDirection h d e t direction

/-- A target-level practical aim need not be the end of every
actual act by that person. Also, being aware of persistence does
not by itself exhibit awareness of the end of this act. -/
structure EvaluativeAimUptake (F : ThroughIIIAgency) where
  aimsAtTarget : F.M.Thing → F.M.Thing → F.M.Time → DesireDirection → Prop
  actTakesThatEnd : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → DesireDirection → Prop
  awareOfEndOfAct : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → DesireDirection → Prop

def EvaluativeAimUptake.toLayer {F : ThroughIIIAgency} (U : EvaluativeAimUptake F) :
    EvaluativeAimLayer F where
  directs h d e t r := U.aimsAtTarget h e t r ∧ U.actTakesThatEnd h d e t r
  awareOfDirection := U.awareOfEndOfAct

theorem evaluatedDesireIffAimAlignmentAwareness {F : ThroughIIIAgency}
    (U : EvaluativeAimUptake F) (h d e : F.M.Thing) (t : F.M.Time) (r : DesireDirection) :
    U.toLayer.DesireAt h d e t r ↔
      U.aimsAtTarget h e t r ∧ U.actTakesThatEnd h d e t r ∧ U.awareOfEndOfAct h d e t r :=
  ⟨fun p => ⟨p.1.1,p.1.2,p.2⟩,fun p => ⟨⟨p.1,p.2.1⟩,p.2.2⟩⟩

/-- Given a registered and consciously directed aim, the act
contributed by the adequate reflection is active and belongs to
a person exercising the same persistence profile. Neither the
aim nor a stronger rival follows from this person's bare agency. -/
theorem IV15ActiveAvoidanceFromRegisteredAim
    (U : EvaluativeAimLayer F) (h b e d : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (i k : F.M.Idea) (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (subject : Q.concerns h e b o) (image : F.N.occurrenceRepresentedBy i b o)
    (bad : V.Bad h e) (uptake : Q.consciouslyUptakes h i k)
    (trueIdea : F.M.isTrueIdea k) (seen : F.N.perceivesOccurrenceIdea h k)
    (adequate : F.N.AdequateIdea k) (origin : F.agency.causedThroughIdea h k d)
    (aim : U.DesireAt h d e t .avoid) :
    Q.concerns h e b o ∧ F.N.occurrenceRepresentedBy i b o ∧ V.Bad h e ∧
      Q.consciouslyUptakes h i k ∧ F.M.isTrueIdea k ∧
      F.layer.affect.Acts h d ∧ F.layer.conatus.SameOperativeProfile h ∧
      F.layer.conatus.tendsToPersist h ∧ U.DesireAt h d e t .avoid :=
  ⟨subject,image,bad,uptake,trueIdea,
    ((F.III01 h k human finite.1 seen).2 d origin).1 adequate,
    (F.layer.III07 h finite).1,F.layer.III06 h finite,aim⟩

end ThroughIIIAgency
end EthicaClosed

#print axioms EthicaClosed.ThroughIIIAgency.IV15ActiveAvoidanceFromRegisteredAim

#print axioms EthicaClosed.ThroughIIIAgency.evaluatedDesireIffAimAlignmentAwareness
