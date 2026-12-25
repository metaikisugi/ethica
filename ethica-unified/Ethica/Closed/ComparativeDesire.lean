import Ethica.Closed.CompetingDesire
import Ethica.Closed.ModalComparativePresence

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII

variable (F : ThroughIIIEmbodied)

def asAgency (G : ScopedAgencyLaws F.affect) : ThroughIIIAgency :=
  ⟨⟨F.C.toThroughII,F.affect,F.conatus,F.conatusLaws,F.duration⟩,G,
    F.C.humanOrigin,F.C.constitution,F.C.partInIntellect⟩

def constitutionalContext (G : ScopedAgencyLaws F.affect) : (F.asAgency G).ConstitutionalContext :=
  ⟨F.C.finiteIdeas,F.C.occurrences,F.C.bodilyComposition⟩

theorem constitutionPreserved (G : ScopedAgencyLaws F.affect) :
    (F.asAgency G).atConstitution (F.constitutionalContext G) = F.C := by
  cases F
  rfl

variable (G : ScopedAgencyLaws F.affect) (A : ThroughIIConstitution.AffectionLayer F.C)
  (V : EthicaPartIV.Vocabulary F.affect) (P : QualitativeExternalPower (F.asAgency G) V)
  (L : DependenceAtEffect (F.asAgency G))
  (B : PassionStrengthLaws (F.asAgency G) (F.constitutionalContext G) A V P L)
  (Q : ConsciousEvaluationLaws (F.asAgency G) V)
  (D : CompetingDesireLaws (F.asAgency G) (F.constitutionalContext G) A V P L B Q)
  {Context : Type _} (J : TemporalImageCore F A) (I : ComparativeImageLaws F A J Context)

structure CircumstantialResistanceLaws where
  inducedComparison : F.M.Thing → F.M.Idea → F.M.Time → Context → Context → F.M.Thing → F.M.Thing → Prop
  strongerComparedDesire : F.M.Thing → F.M.Time → Context → Context → F.M.Thing → F.M.Thing → Prop
  presentPleasing : F.M.Case → F.M.Thing → F.M.Thing → Prop
  easierToCheckWith : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  presentCompetitorInScopedComparison :
    ∀ w h p q i t a c d0 d1, inducedComparison h i t a c d0 d1 → D.fromPassiveAffect w h p q →
      (D.restrainedBy w h d0 q ∨ D.extinguishedBy w h d0 q) → presentPleasing w h q
  desireComparisonPreservesAffectDifference :
    ∀ h i t a c d0 d1, inducedComparison h i t a c d0 d1 →
      I.strongerAffect h i t a c → strongerComparedDesire h t a c d0 d1
  sameCompetitorChecksWeakerMoreReadily :
    ∀ w a c h t d0 d1 q, presentPleasing w h q → strongerComparedDesire h t a c d0 d1 →
      (D.restrainedBy w h d0 q ∨ D.extinguishedBy w h d0 q) → easierToCheckWith w h q d1 d0

variable (U : CircumstantialResistanceLaws F G A V P L B Q D J I)

/-- Inputs for the present evaluation. The compared weaker desire need
not be a second actual episode of the same mind. -/
structure PresentDesireSetting (h g b e : F.M.Thing) (o : F.M.Operation) where
  human : F.N.human h
  finite : F.M.FiniteDeterminate h
  god : F.M.God g
  own : F.N.directMindObject h b
  occurs : F.N.objectOccurrence b o
  subject : Q.concerns h e b o
  goodOrBad : V.Good h e ∨ V.Bad h e
  singular : V.eligibleSingular h
  knownOrigin : ∀ i k, F.N.occurrenceRepresentedBy i b o →
    F.M.ideatum k = .existence (F.N.ideaMode i) →
    F.M.isTrueIdea k ∧ F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k

variable (R : F.C.ReflectionLayer) (T : MetaperceptionBridges F.N R.links)
include R T

theorem easierFromSameComparison (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (a c : Context) (i : F.M.Idea) (d1 : F.M.Thing)
    (setting : PresentDesireSetting F G V Q h g b e o)
    (more : I.strongerAffect h i t a c)
    (linked : ∀ j k d0, D.fromConsciousEvaluation h e b o j k d0 → U.inducedComparison h i t a c d0 d1) :
    ∃ w d0 q, F.M.isCase w ∧ U.presentPleasing w h q ∧ U.easierToCheckWith w h q d1 d0 := by
  obtain ⟨j,k,d0,evaluation,_,_,w,p,q,admissible,comes,_,_,stopped⟩ :=
    (F.asAgency G).IV15 (F.constitutionalContext G) A V P L B Q D R T h g b e o
      setting.human setting.finite setting.god setting.own setting.occurs setting.subject
      setting.goodOrBad setting.singular setting.knownOrigin
  have aligned := linked j k d0 evaluation
  have greater := U.desireComparisonPreservesAffectDifference h i t a c d0 d1 aligned more
  have present := U.presentCompetitorInScopedComparison w h p q i t a c d0 d1 aligned comes stopped
  exact ⟨w,d0,q,admissible,present,U.sameCompetitorChecksWeakerMoreReadily w a c h t d0 d1 q present greater stopped⟩

theorem IV16 (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (a c : Context) (d1 : F.M.Thing) (setting : PresentDesireSetting F G V Q h g b e o)
    (body : F.N.Body e) (affects : A.imagination.affectAt b e o t)
    (unblocked : ¬ A.imagination.blocksPresence h e t)
    (now : I.placedOnSide h e t a .present) (future : I.placedOnSide h e t c .future)
    (comparison : ∀ i, F.N.occurrenceRepresentedBy i b o →
      (J.dated h i t .present ∧ J.isolated h i t .present ∧
        J.dated h i t .future ∧ J.isolated h i t .future) ∧
      (I.attends h e i t a ∧ I.attends h e i t c) ∧ I.otherwiseComparable h e i t a c)
    (linked : ∀ i, F.N.occurrenceRepresentedBy i b o →
      ∀ j k d0, D.fromConsciousEvaluation h e b o j k d0 → U.inducedComparison h i t a c d0 d1) :
    ∃ w d0 q, F.M.isCase w ∧ U.presentPleasing w h q ∧ U.easierToCheckWith w h q d1 d0 := by
  obtain ⟨i,rep,compares⟩ := F.IV09c A J I h g b e o t a c .future
    setting.human setting.finite.1 setting.god setting.own body affects unblocked (.inr rfl) now future
  obtain ⟨⟨dateNow,onlyNow,dateFuture,onlyFuture⟩,both,same⟩ := comparison i rep
  have stronger := (compares dateNow onlyNow dateFuture onlyFuture both same).2.2
  exact F.easierFromSameComparison G A V P L B Q D J I U R T h g b e o t a c i d1
    setting stronger (linked i rep)

/-- A presentation-scoped reconstruction of IV.16. The same operation
    is fixed before comparison. The present rival found by IV.15 is
    situated in a Case, not in either of the comparison viewpoints. -/
theorem IV16WithFixedPresentation (h g b e : F.M.Thing) (o : F.M.Operation)
    (t : F.M.Time) (i : F.M.Idea) (a c : Context) (d1 : F.M.Thing)
    (setting : PresentDesireSetting F G V Q h g b e o)
    (fixed : CommonImageComparison F A h b e o i t)
    (pair : ComparablePair F A J I fixed a c)
    (now : I.presentsNowIn h e t a) (excludes : I.excludesNowIn h e t c)
    (future : I.placedOnSide h e t c .future)
    (linked : ∀ j k d0, D.fromConsciousEvaluation h e b o j k d0 →
      I.placedOnSide h e t c .future → U.inducedComparison h i t a c d0 d1) :
    ∃ w d0 q, F.M.isCase w ∧ U.presentPleasing w h q ∧ U.easierToCheckWith w h q d1 d0 := by
  have higher := (F.IV09Compare A J I h b e o i t a c fixed.represented fixed.appearance
    pair.1 pair.2 (I.presentComparedToExclusion h e t a c now excludes)).2
  exact F.easierFromSameComparison G A V P L B Q D J I U R T h g b e o t a c i d1
    setting higher (fun j k d0 cause => linked j k d0 cause future)

theorem IV17 (H : ModalComparisonLaws F A J I V)
    (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (a close later c : Context) (i : F.M.Idea) (d1 : F.M.Thing)
    (setting : PresentDesireSetting F G V Q h g b e o)
    (fixed : CommonImageComparison F A h b e o i t)
    (pc : ComparablePair F A J I fixed a close)
    (cf : ComparablePair F A J I fixed close later)
    (fc : ComparablePair F A J I fixed later c)
    (now : I.placedOnSide h e t a .present) (nearTime : I.placedOnSide h e t close .future)
    (farTime : I.placedOnSide h e t later .future)
    (same : J.bodilyAspect i .present = J.bodilyAspect i .future)
    (near : I.imaginedAsNearer h e t close later)
    (possible : V.PossibleByCauses e) (contingent : V.ContingentByEssence e)
    (futureView : H.imaginedPossibleFuture h e t later) (contingentView : H.imaginedContingent h e t c)
    (kA : H.knowsNotNow h e t later) (kC : H.knowsNotNow h e t c)
    (linked : ∀ j k d0, D.fromConsciousEvaluation h e b o j k d0 → U.inducedComparison h i t a c d0 d1) :
    ∃ w d0 q, F.M.isCase w ∧ U.presentPleasing w h q ∧ U.easierToCheckWith w h q d1 d0 := by
  have stronger := F.IV12c A J I V H fixed a close later c pc cf fc now nearTime farTime
    same near possible contingent futureView contingentView kA kC
  exact F.easierFromSameComparison G A V P L B Q D J I U R T h g b e o t a c i d1 setting stronger linked

end EthicaClosed.ThroughIIIEmbodied
