import Ethica.Closed.TemporalImages

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII

variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)

/-- Comparison viewpoints need not be alternative admissible worlds.
    The default preserves the previous signatures for clients that
    really do use the same case space. -/
structure ComparativeImageLaws (V : TemporalImageCore F A)
    (Context : Type _ := F.M.Case) where
  attends : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Time → Context → Prop
  otherwiseComparable : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Time → Context → Context → Prop
  presentsNowIn : F.M.Thing → F.M.Thing → F.M.Time → Context → Prop
  excludesNowIn : F.M.Thing → F.M.Thing → F.M.Time → Context → Prop
  lessExcluding : F.M.Thing → F.M.Thing → F.M.Time → Context → Context → Prop
  strongerImage : F.M.Thing → F.M.Idea → F.M.Time → Context → Context → Prop
  strongerAffect : F.M.Thing → F.M.Idea → F.M.Time → Context → Context → Prop
  placedOnSide : F.M.Thing → F.M.Thing → F.M.Time → Context → TimeReference → Prop
  imaginedAsNearer : F.M.Thing → F.M.Thing → F.M.Time → Context → Context → Prop
  lessExclusionStrengthensSameImage :
    ∀ h e i t a c, A.imagination.presentsAsHere h e i t → attends h e i t a → attends h e i t c →
      otherwiseComparable h e i t a c → lessExcluding h e t a c → strongerImage h i t a c
  imageStrengthTransfersToAffect :
    ∀ h b e o i t a c, F.N.occurrenceRepresentedBy i b o →
      attends h e i t a → attends h e i t c → strongerImage h i t a c → strongerAffect h i t a c
  presentComparedToExclusion :
    ∀ h e t a c, presentsNowIn h e t a → excludesNowIn h e t c → lessExcluding h e t a c
  timeSideSuppliesExclusion :
    ∀ h e i t a c r, (r = .past ∨ r = .future) → placedOnSide h e t a .present →
      placedOnSide h e t c r → V.bodilyAspect i .present = V.bodilyAspect i r →
      presentsNowIn h e t a ∧ excludesNowIn h e t c
  nearOnSameSideLessExcluding :
    ∀ h e t a c r, (r = .past ∨ r = .future) → placedOnSide h e t a r →
      placedOnSide h e t c r → imaginedAsNearer h e t a c → lessExcluding h e t a c

variable {Context : Type _} (V : TemporalImageCore F A) (D : ComparativeImageLaws F A V Context)

theorem IV09Compare (h b e : F.M.Thing) (o : F.M.Operation) (i : F.M.Idea) (t : F.M.Time)
    (a c : Context) (rep : F.N.occurrenceRepresentedBy i b o)
    (here : A.imagination.presentsAsHere h e i t) (both : D.attends h e i t a ∧ D.attends h e i t c)
    (same : D.otherwiseComparable h e i t a c) (less : D.lessExcluding h e t a c) :
    D.strongerImage h i t a c ∧ D.strongerAffect h i t a c := by
  have img := D.lessExclusionStrengthensSameImage h e i t a c here both.1 both.2 same less
  exact ⟨img,D.imageStrengthTransfersToAffect h b e o i t a c rep both.1 both.2 img⟩

theorem IV09 (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (a c : Context) (human : F.N.human h) (actual : F.M.Exists h) (god : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (present : D.presentsNowIn h e t a) (excludes : D.excludesNowIn h e t c) :
    ∃ i, F.N.occurrenceRepresentedBy i b o ∧ A.imagination.presentsAsHere h e i t ∧
      (D.attends h e i t a ∧ D.attends h e i t c → D.otherwiseComparable h e i t a c →
        D.strongerImage h i t a c ∧ D.strongerAffect h i t a c) := by
  obtain ⟨i,rep,_,_,here⟩ := F.C.II17 A h g b e human actual god own body o t affects unblocked
  exact ⟨i,rep,here,fun both same => F.IV09Compare A V D h b e o i t a c rep here both same
    (D.presentComparedToExclusion h e t a c present excludes)⟩

theorem IV09c (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (a c : Context) (r : TimeReference) (human : F.N.human h) (actual : F.M.Exists h)
    (god : F.M.God g) (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (side : r = .past ∨ r = .future) (present : D.placedOnSide h e t a .present)
    (other : D.placedOnSide h e t c r) :
    ∃ i, F.N.occurrenceRepresentedBy i b o ∧
      (V.dated h i t .present → V.isolated h i t .present → V.dated h i t r → V.isolated h i t r →
        D.attends h e i t a ∧ D.attends h e i t c → D.otherwiseComparable h e i t a c →
        V.bodilyAspect i .present = V.bodilyAspect i r ∧
          D.strongerImage h i t a c ∧ D.strongerAffect h i t a c) := by
  obtain ⟨i,rep,_,_,here,isolated⟩ := F.III18 A V h g b e o t human actual god own body affects unblocked
  refine ⟨i,rep,?_⟩
  intro presentDate presentOnly otherDate otherOnly both same
  have bodyEq := (isolated .present r presentDate presentOnly otherDate otherOnly).1
  obtain ⟨now,excluded⟩ := D.timeSideSuppliesExclusion h e i t a c r side present other bodyEq
  exact ⟨bodyEq,F.IV09Compare A V D h b e o i t a c rep here both same
    (D.presentComparedToExclusion h e t a c now excluded)⟩

theorem IV10 (h b e : F.M.Thing) (o : F.M.Operation) (i : F.M.Idea) (t : F.M.Time)
    (a c : Context) (r : TimeReference) (rep : F.N.occurrenceRepresentedBy i b o)
    (here : A.imagination.presentsAsHere h e i t) (both : D.attends h e i t a ∧ D.attends h e i t c)
    (same : D.otherwiseComparable h e i t a c) (side : r = .past ∨ r = .future)
    (first : D.placedOnSide h e t a r) (second : D.placedOnSide h e t c r)
    (near : D.imaginedAsNearer h e t a c) :
    D.strongerImage h i t a c ∧ D.strongerAffect h i t a c :=
  F.IV09Compare A V D h b e o i t a c rep here both same
    (D.nearOnSameSideLessExcluding h e t a c r side first second near)

namespace EpisodeComparison

/-- Only the rules actually used in this comparison. The predicates
remain indexed by the very episode; no observational comparison is
transported between two operations represented by the same idea. -/
structure Laws {T O K I C : Type} (h b e : T) (o : O) (t : K) (i : I) where
  comparable : C → C → Prop
  placedOnSide : C → TimeReference → Prop
  presentsNow : C → Prop
  excludesNow : C → Prop
  lessExcluding : C → C → Prop
  strongerImage : C → C → Prop
  strongerAffect : C → C → Prop
  extentOfTemporalExclusion :
    ∀ (v w : DatedEpisodeView h b e o t i) a c,
      v.reference = .present → (w.reference = .past ∨ w.reference = .future) →
      placedOnSide a v.reference → placedOnSide c w.reference →
      v.component = w.component → presentsNow a ∧ excludesNow c
  presentComparedToExclusion :
    ∀ a c, presentsNow a → excludesNow c → lessExcluding a c
  lessExclusionStrengthensImage :
    ∀ a c, comparable a c → lessExcluding a c → strongerImage a c
  imageStrengthTransfersToAffect :
    ∀ a c, comparable a c → strongerImage a c → strongerAffect a c

theorem strictComparison {T O K I C : Type} {h b e : T} {o : O} {t : K} {i : I}
    (L : @Laws T O K I C h b e o t i) (a c : C)
    (same : L.comparable a c) (less : L.lessExcluding a c) :
    L.strongerImage a c ∧ L.strongerAffect a c := by
  have image := L.lessExclusionStrengthensImage a c same less
  exact ⟨image,L.imageStrengthTransfersToAffect a c same image⟩

theorem IV09cSelectedEpisode {T O K I C : Type} {h b e : T} {o : O} {t : K} {i : I}
    (L : @Laws T O K I C h b e o t i) (v w : DatedEpisodeView h b e o t i) (a c : C)
    (present : v.reference = .present) (other : w.reference = .past ∨ w.reference = .future)
    (sideA : L.placedOnSide a v.reference) (sideC : L.placedOnSide c w.reference)
    (same : L.comparable a c) :
    v.component = w.component ∧ L.strongerImage a c ∧ L.strongerAffect a c := by
  have scope := (III18EpisodeContribution v w (fun _ _ _ op _ _ => op)).1
  obtain ⟨now,excluded⟩ := L.extentOfTemporalExclusion v w a c present other sideA sideC scope
  exact ⟨scope,strictComparison L a c same (L.presentComparedToExclusion a c now excluded)⟩

/-- The image and its represented operation come from II.17, not
from an extra premise. The remaining condition is stated only on
that particular image and episode, under explicitly supplied views. -/
theorem IV09cThroughII17 (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h)
    (god : F.M.God g) (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t) :
    ∃ i, F.N.occurrenceRepresentedBy i b o ∧ F.M.Exists (F.N.ideaMode i) ∧
      F.N.perceivesOccurrenceIdea h i ∧ A.imagination.presentsAsHere h e i t ∧
      ∀ (C : Type) (L : @Laws _ _ _ _ C h b e o t i)
        (v w : DatedEpisodeView h b e o t i) (a c : C),
        v.reference = .present → (w.reference = .past ∨ w.reference = .future) →
        L.placedOnSide a v.reference → L.placedOnSide c w.reference → L.comparable a c →
        v.component = w.component ∧ L.strongerImage a c ∧ L.strongerAffect a c := by
  obtain ⟨i,rep,live,seen,here⟩ := F.C.II17 A h g b e human actual god own body o t affects unblocked
  exact ⟨i,rep,live,seen,here,fun _ L v w a c => IV09cSelectedEpisode L v w a c⟩

theorem IV10SelectedEpisode {T O K I C : Type} {h b e : T} {o : O} {t : K} {i : I}
    (L : @Laws T O K I C h b e o t i) (v w : DatedEpisodeView h b e o t i)
    (a c : C) (r : TimeReference) (side : r = .past ∨ r = .future)
    (dateA : v.reference = r) (dateC : w.reference = r)
    (placeA : L.placedOnSide a v.reference) (placeC : L.placedOnSide c w.reference)
    (same : L.comparable a c) (near : C → C → Prop) (closer : near a c)
    (nearerExcludesLess : ∀ a c r, (r = .past ∨ r = .future) →
      L.placedOnSide a r → L.placedOnSide c r → near a c → L.lessExcluding a c) :
    L.strongerImage a c ∧ L.strongerAffect a c :=
  strictComparison L a c same (nearerExcludesLess a c r side
    (dateA ▸ placeA) (dateC ▸ placeC) closer)

end EpisodeComparison

end EthicaClosed.ThroughIIIEmbodied

#print axioms EthicaClosed.ThroughIIIEmbodied.EpisodeComparison.IV09cSelectedEpisode

#print axioms EthicaClosed.ThroughIIIEmbodied.EpisodeComparison.IV09cThroughII17
#print axioms EthicaClosed.ThroughIIIEmbodied.EpisodeComparison.IV10SelectedEpisode
