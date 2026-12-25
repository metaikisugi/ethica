import Ethica.PartIII.Awareness

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : Vocabulary N} {W : BodyMotion N}
variable {Q : HumanBodyVocabulary W} (J : ImaginationVocabulary Q)
variable (C : ConatusVocabulary A) (U : ParallelPowerBridges A)

def BodilyGain (b e : M.Thing) (s t : M.Time) : Prop :=
  A.capacityAt b s < A.capacityAt b t ∨ A.supportsExercise e b

def BodilyLoss (b e : M.Thing) (s t : M.Time) : Prop :=
  A.capacityAt b t < A.capacityAt b s ∨ A.impedesExercise e b

def MentalGain (h : M.Thing) (i : M.Idea) (s t : M.Time) : Prop :=
  U.thinkingCapacity h s < U.thinkingCapacity h t ∨ U.supportsThinking i h

def MentalLoss (h : M.Thing) (i : M.Idea) (s t : M.Time) : Prop :=
  U.thinkingCapacity h t < U.thinkingCapacity h s ∨ U.hampersThinking i h

structure ImaginativeEffortBridges where
  exertionTowardImage : M.Thing → M.Thing → M.Time → Prop
  exertionTowardRecall : M.Thing → M.Thing → M.Time → Prop
  aversionToImage : M.Thing → M.Thing → M.Time → Prop
  excludesAsPresent : M.Thing → M.Thing → Prop
  b12SameEpisodeLinksCauseAndImage :
    ∀ h b e o t i, N.directMindObject h b → J.affectAt b e o t →
      N.perceivesOccurrenceIdea h i → J.presentsAsHere h e i t →
      ∃ m, M.ideatum i = .existence m ∧ M.causes m (.existence b) ∧
        A.isBodilyModificationOf m b ∧ A.ideaOfModification i m ∧
        (A.supportsExercise e b → A.supportsExercise m b) ∧
        (A.impedesExercise e b → A.impedesExercise m b)
  b12PersistenceFavorsPowerGain :
    ∀ h e i s t, C.tendsToPersist h → N.perceivesOccurrenceIdea h i →
      J.presentsAsHere h e i t → MentalGain U h i s t → exertionTowardImage h e t
  b13PossibleCounterimage :
    ∀ h e i s t, N.perceivesOccurrenceIdea h i → J.presentsAsHere h e i t →
      MentalLoss U h i s t → ∃ d, excludesAsPresent d e
  b13CounterimageWouldBlock :
    ∀ h d e t, excludesAsPresent d e → ImaginesAt Q J h d t → J.blocksPresence h e t
  b13PersistenceFavorsRecall :
    ∀ h d e i s t, C.tendsToPersist h → N.perceivesOccurrenceIdea h i →
      J.presentsAsHere h e i t → MentalLoss U h i s t → excludesAsPresent d e →
      (ImaginesAt Q J h d t → J.blocksPresence h e t) → exertionTowardRecall h d t
  b13AttemptToExcludeIsAversion :
    ∀ h d e t, excludesAsPresent d e → exertionTowardRecall h d t → aversionToImage h e t

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : Vocabulary T.val.val} {W : BodyMotion T.val.val}
variable (Q : HumanBodyVocabulary W) (J : ImaginationVocabulary Q)
variable (C : ConatusVocabulary A) (U : ParallelPowerBridges A)
variable (B : C.ConatusBridges) (E : ImaginativeEffortBridges J C U)

include E in
theorem powersOfSameImaginedEpisode
    (h b e : S.val.val.Thing) (j : S.val.val.Idea) (o : S.val.val.Operation)
    (s t : S.val.val.Time) (db : T.val.val.directMindObject h b)
    (rj : S.val.val.ideatum j = .existence b) (aff : J.affectAt b e o t)
    (im : ImaginesAt Q J h e t) :
    ∃ i, T.val.val.perceivesOccurrenceIdea h i ∧ J.presentsAsHere h e i t ∧
      (BodilyGain (A := A) b e s t → MentalGain U h i s t) ∧
      (BodilyLoss (A := A) b e s t → MentalLoss U h i s t) := by
  obtain ⟨i,seen,present⟩ := im
  obtain ⟨m,ri,edge,change,idea,helpsTo,impedesTo⟩ := E.b12SameEpisodeLinksCauseAndImage h b e o t i db aff seen present
  obtain ⟨gain,loss,helps,hinders⟩ := III11 S T U h b m i j s t db rj ri change idea edge
  exact ⟨i,seen,present,fun x => x.elim (Or.inl ∘ gain) (Or.inr ∘ helps ∘ helpsTo),
    fun x => x.elim (Or.inl ∘ loss) (Or.inr ∘ hinders ∘ impedesTo)⟩

include B
theorem III12 (H : HumanEssenceBridges T.val.val) (B₀ : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (L : InteractionLaws W) (R : AffectionContent W)
    (K : ImaginationBridges Q J R)
    (h g b e : S.val.val.Thing) (hum : T.val.val.human h)
    (ah : S.val.val.Exists h) (ng : ∀ x, S.val.val.God x → h ≠ x)
    (hg : S.val.val.God g) (body : T.val.val.Body b) (other : T.val.val.Body e)
    (db : T.val.val.directMindObject h b) (j : S.val.val.Idea)
    (primary : T.val.val.primaryIdeaFor j h) (rj : S.val.val.ideatum j = .existence b)
    (hb : S.val.val.FiniteDeterminate b) (o : S.val.val.Operation) (s t : S.val.val.Time)
    (aff : J.affectAt b e o t) (openImage : ¬ J.blocksPresence h e t)
    (gain : BodilyGain (A := A) b e s t) : E.exertionTowardImage h e t := by
  have im := EthicaPartII.Extended.II17 S T H B₀ P F O W Q L R J K
    h g b e hum ah hg body other db j primary rj hb o t aff openImage
  obtain ⟨i,seen,present,helps,_⟩ := powersOfSameImaginedEpisode S T Q J C U E h b e j o s t db rj aff im
  exact E.b12PersistenceFavorsPowerGain h e i s t (III06 S T C B h ah ng) seen present (helps gain)

theorem III13 (h b e : S.val.val.Thing) (ah : S.val.val.Exists h)
    (ng : ∀ x, S.val.val.God x → h ≠ x) (j : S.val.val.Idea)
    (o : S.val.val.Operation) (s t : S.val.val.Time) (db : T.val.val.directMindObject h b)
    (rj : S.val.val.ideatum j = .existence b) (aff : J.affectAt b e o t)
    (im : ImaginesAt Q J h e t) (loss : BodilyLoss (A := A) b e s t) :
    ∃ d, E.excludesAsPresent d e ∧ E.exertionTowardRecall h d t := by
  obtain ⟨i,seen,present,_,loses⟩ := powersOfSameImaginedEpisode S T Q J C U E h b e j o s t db rj aff im
  obtain ⟨d,ex⟩ := E.b13PossibleCounterimage h e i s t seen present (loses loss)
  exact ⟨d,ex,E.b13PersistenceFavorsRecall h d e i s t (III06 S T C B h ah ng)
    seen present (loses loss) ex (E.b13CounterimageWouldBlock h d e t ex)⟩

theorem III13c (h b e : S.val.val.Thing) (ah : S.val.val.Exists h)
    (ng : ∀ x, S.val.val.God x → h ≠ x) (j : S.val.val.Idea)
    (o : S.val.val.Operation) (s t : S.val.val.Time) (db : T.val.val.directMindObject h b)
    (rj : S.val.val.ideatum j = .existence b) (aff : J.affectAt b e o t)
    (im : ImaginesAt Q J h e t) (loss : BodilyLoss (A := A) b e s t) :
    E.aversionToImage h e t := by
  obtain ⟨d,ex,effort⟩ := III13 S T Q J C U B E h b e ah ng j o s t db rj aff im loss
  exact E.b13AttemptToExcludeIsAversion h d e t ex effort
end Extended

/-- Blocking a presentation need not remove the represented thing. -/
theorem counterimageNeedNotDestroyItsObject :
    ∃ present blocker actual : Bool → Prop,
      (∀ x, blocker x → ¬ present x) ∧ blocker true ∧ actual true :=
  ⟨fun i => i = false, fun i => i = true, fun _ => True,
    fun _ h p => Bool.noConfusion (h.symm.trans p), rfl, trivial⟩

end EthicaPartIII
#print axioms EthicaPartIII.Extended.III12
#print axioms EthicaPartIII.Extended.III13
#print axioms EthicaPartIII.Extended.III13c
