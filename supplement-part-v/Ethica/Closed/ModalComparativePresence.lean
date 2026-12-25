import Ethica.Closed.ComparativePresence
import Ethica.PartIV.Core

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII

variable {Context : Type _} (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (V : TemporalImageCore F A) (D : ComparativeImageLaws F A V Context)
  (W : EthicaPartIV.Vocabulary F.affect)

structure ModalComparisonLaws where
  imaginedNecessary : F.M.Thing → F.M.Thing → F.M.Time → Context → Prop
  imaginedNonnecessary : F.M.Thing → F.M.Thing → F.M.Time → Context → Prop
  imaginedPossibleFuture : F.M.Thing → F.M.Thing → F.M.Time → Context → Prop
  imaginedContingent : F.M.Thing → F.M.Thing → F.M.Time → Context → Prop
  knowsNotNow : F.M.Thing → F.M.Thing → F.M.Time → Context → Prop
  supportsExistenceByImage : F.M.Thing → F.M.Thing → F.M.Time → Context → Prop
  necessaryViewAffirmsNow :
    ∀ h e t a, imaginedNecessary h e t a → D.presentsNowIn h e t a
  nonnecessaryViewExcludesInComparison :
    ∀ h e t c, imaginedNonnecessary h e t c → D.excludesNowIn h e t c
  futureSupportWithUndecidedCauses :
    ∀ h e t a, W.PossibleByCauses e → imaginedPossibleFuture h e t a →
      supportsExistenceByImage h e t a
  noSupportWithUndecidedEssence :
    ∀ h e t c, W.ContingentByEssence e → imaginedContingent h e t c →
      ¬ supportsExistenceByImage h e t c
  supportLessExcludingWithSharedAbsence :
    ∀ h e t a c, knowsNotNow h e t a → knowsNotNow h e t c →
      supportsExistenceByImage h e t a → ¬ supportsExistenceByImage h e t c →
      D.lessExcluding h e t a c
  strictAffectComparisonComposes :
    ∀ h i t a c d, D.strongerAffect h i t a c → D.strongerAffect h i t c d →
      D.strongerAffect h i t a d

structure CommonImageComparison (h b e : F.M.Thing) (o : F.M.Operation) (i : F.M.Idea) (t : F.M.Time) where
  represented : F.N.occurrenceRepresentedBy i b o
  appearance : A.imagination.presentsAsHere h e i t

def ComparablePair {h b e : F.M.Thing} {o : F.M.Operation} {i : F.M.Idea} {t : F.M.Time}
    (_ : CommonImageComparison F A h b e o i t) (a c : Context) : Prop :=
  (D.attends h e i t a ∧ D.attends h e i t c) ∧ D.otherwiseComparable h e i t a c

variable (L : ModalComparisonLaws F A V D W)
variable {h b e : F.M.Thing} {o : F.M.Operation} {i : F.M.Idea} {t : F.M.Time}
variable (E : CommonImageComparison F A h b e o i t)

theorem IV11 (a c : Context) (pair : ComparablePair F A V D E a c)
    (necessary : L.imaginedNecessary h e t a) (nonnecessary : L.imaginedNonnecessary h e t c) :
    D.strongerAffect h i t a c :=
  (F.IV09Compare A V D h b e o i t a c E.represented E.appearance pair.1 pair.2
    (D.presentComparedToExclusion h e t a c (L.necessaryViewAffirmsNow h e t a necessary)
      (L.nonnecessaryViewExcludesInComparison h e t c nonnecessary))).2

theorem IV12 (a c : Context) (pair : ComparablePair F A V D E a c)
    (possible : W.PossibleByCauses e) (contingent : W.ContingentByEssence e)
    (possibleView : L.imaginedPossibleFuture h e t a) (contingentView : L.imaginedContingent h e t c)
    (kA : L.knowsNotNow h e t a) (kC : L.knowsNotNow h e t c) :
    D.strongerAffect h i t a c := by
  have hasSupport := L.futureSupportWithUndecidedCauses h e t a possible possibleView
  have noSupport := L.noSupportWithUndecidedEssence h e t c contingent contingentView
  have less := L.supportLessExcludingWithSharedAbsence h e t a c kA kC hasSupport noSupport
  exact (F.IV09Compare A V D h b e o i t a c E.represented E.appearance pair.1 pair.2 less).2

theorem IV12c (a close later c : Context)
    (pc : ComparablePair F A V D E a close)
    (cf : ComparablePair F A V D E close later)
    (fc : ComparablePair F A V D E later c)
    (hNow : D.placedOnSide h e t a .present) (hClose : D.placedOnSide h e t close .future)
    (hFar : D.placedOnSide h e t later .future)
    (isolatedEq : V.bodilyAspect i .present = V.bodilyAspect i .future)
    (near : D.imaginedAsNearer h e t close later)
    (possible : W.PossibleByCauses e) (contingent : W.ContingentByEssence e)
    (possibleView : L.imaginedPossibleFuture h e t later) (contingentView : L.imaginedContingent h e t c)
    (kA : L.knowsNotNow h e t later) (kC : L.knowsNotNow h e t c) :
    D.strongerAffect h i t a c := by
  obtain ⟨now,absent⟩ := D.timeSideSuppliesExclusion h e i t a close .future (.inr rfl)
    hNow hClose isolatedEq
  have first := (F.IV09Compare A V D h b e o i t a close E.represented E.appearance pc.1 pc.2
    (D.presentComparedToExclusion h e t a close now absent)).2
  have second := (F.IV10 A V D h b e o i t close later .future E.represented E.appearance cf.1 cf.2
    (.inr rfl) hClose hFar near).2
  have third := F.IV12 A V D W L E later c fc possible contingent possibleView contingentView kA kC
  exact L.strictAffectComparisonComposes h i t a later c
    (L.strictAffectComparisonComposes h i t a close later first second) third

namespace EpisodeComparison

section ScopedModal
variable {T O K I C : Type} {h b e : T} {o : O} {t : K} {i : I}
variable (Q : @Laws T O K I C h b e o t i)

/-- No actual existence follows merely from the imagined modal
classification. Only the marked present/absent presentations are
inputs to the shared comparison. -/
theorem IV11SelectedEpisode (a c : C) (same : Q.comparable a c)
    (asNecessary asNonnecessary : C → Prop)
    (necessary : asNecessary a) (nonnecessary : asNonnecessary c)
    (necessaryAffirms : asNecessary a → Q.presentsNow a)
    (nonnecessaryExcludes : asNonnecessary c → Q.excludesNow c) :
    Q.strongerAffect a c :=
  (strictComparison Q a c same (Q.presentComparedToExclusion a c
    (necessaryAffirms necessary) (nonnecessaryExcludes nonnecessary))).2

/-- Knowing the target is absent now is held fixed on both sides.
The contrast is the support given to its existence by the image,
not the mere fact that a cause or an essence was considered. -/
theorem IV12SelectedEpisode (a c : C) (same : Q.comparable a c)
    (knowsAbsent supportsByImage : C → Prop)
    (absentA : knowsAbsent a) (absentC : knowsAbsent c)
    (supportA : supportsByImage a) (supportC : ¬ supportsByImage c)
    (weakerWithSupport : knowsAbsent a → knowsAbsent c →
      supportsByImage a → (¬ supportsByImage c) → Q.lessExcluding a c) :
    Q.strongerAffect a c :=
  (strictComparison Q a c same (weakerWithSupport absentA absentC supportA supportC)).2

/-- Compose the comparisons without changing which body, operation,
image or actual time is being compared. No global ordering or
numeric scale is assumed, only transitivity on the required links. -/
theorem IV12cSelectedEpisode (a close later c : C)
    (v nearView farView : DatedEpisodeView h b e o t i)
    (present : v.reference = .present) (dateNear : nearView.reference = .future)
    (dateFar : farView.reference = .future)
    (sideA : Q.placedOnSide a v.reference) (sideNear : Q.placedOnSide close nearView.reference)
    (sideFar : Q.placedOnSide later farView.reference)
    (pc : Q.comparable a close) (cf : Q.comparable close later) (fc : Q.comparable later c)
    (near : C → C → Prop) (closer : near close later)
    (nearerExcludesLess : ∀ x y r, (r = .past ∨ r = .future) →
      Q.placedOnSide x r → Q.placedOnSide y r → near x y → Q.lessExcluding x y)
    (knowsAbsent supportsByImage : C → Prop)
    (absentLater : knowsAbsent later) (absentC : knowsAbsent c)
    (supportLater : supportsByImage later) (supportC : ¬ supportsByImage c)
    (weakerWithSupport : knowsAbsent later → knowsAbsent c →
      supportsByImage later → (¬ supportsByImage c) → Q.lessExcluding later c)
    (firstTrans : Q.strongerAffect a close → Q.strongerAffect close later → Q.strongerAffect a later)
    (lastTrans : Q.strongerAffect a later → Q.strongerAffect later c → Q.strongerAffect a c) :
    Q.strongerAffect a c := by
  have first := (IV09cSelectedEpisode Q v nearView a close present (.inr dateNear) sideA sideNear pc).2.2
  have second := (IV10SelectedEpisode Q nearView farView close later .future (.inr rfl)
    dateNear dateFar sideNear sideFar cf near closer nearerExcludesLess).2
  have third := IV12SelectedEpisode Q later c fc knowsAbsent supportsByImage
    absentLater absentC supportLater supportC weakerWithSupport
  exact lastTrans (firstTrans first second) third

end ScopedModal
end EpisodeComparison

end EthicaClosed.ThroughIIIEmbodied

#print axioms EthicaClosed.ThroughIIIEmbodied.EpisodeComparison.IV11SelectedEpisode
#print axioms EthicaClosed.ThroughIIIEmbodied.EpisodeComparison.IV12SelectedEpisode
#print axioms EthicaClosed.ThroughIIIEmbodied.EpisodeComparison.IV12cSelectedEpisode
