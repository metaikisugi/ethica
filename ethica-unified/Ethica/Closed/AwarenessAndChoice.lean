import Ethica.Closed.RationalTimeAndFear

namespace EthicaClosed.ThroughIIIAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIAgency) (K : F.ConstitutionalContext)
  (V : EthicaPartIV.Vocabulary F.layer.affect) (B : ConsciousEvaluationLaws F V)

structure BadAwarenessLink where
  sameAwarenessCarriesInhibitorySource :
    ∀ h e b o i k, B.concerns h e b o → F.N.occurrenceRepresentedBy i b o →
      F.M.ideatum k = .existence (F.N.ideaMode i) →
      B.sadnessAs h b o i → B.consciouslyUptakes h i k → B.warrantsObstructionAttribution h e o →
      ∃ d, F.N.perceivesOccurrenceIdea h i ∧ F.agency.causedThroughIdea h i d ∧ F.layer.affect.Suffers h d

theorem IV64WithExactPassiveWitness (R : (F.atConstitution K).ReflectionLayer)
    (T : MetaperceptionBridges (F.atConstitution K).N R.links)
    (L : BadAwarenessLink F V B)
    (h g b e : F.M.Thing) (o : F.M.Operation) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g) (own : F.N.directMindObject h b)
    (occurs : F.N.objectOccurrence b o) (subject : B.concerns h e b o) (bad : V.Bad h e) :
    ∃ i k d, F.N.occurrenceRepresentedBy i b o ∧
      F.M.ideatum k = .existence (F.N.ideaMode i) ∧
      B.consciouslyUptakes h i k ∧ F.N.perceivesOccurrenceIdea h i ∧
      F.agency.causedThroughIdea h i d ∧ F.layer.affect.Suffers h d ∧ ¬ F.N.AdequateIdea i := by
  obtain ⟨i,k,rep,tag,_,badCase⟩ := F.IV08 K V B R T h g b e o human finite god own occurs subject
  obtain ⟨sad,up,attribution⟩ := badCase.mp bad
  obtain ⟨d,seen,source,passive⟩ := L.sameAwarenessCarriesInhibitorySource h e b o i k
    subject rep tag sad up attribution
  have active := ((F.III01 h i human finite.1 seen).2 d source).1
  exact ⟨i,k,d,rep,tag,up,seen,source,passive,fun ad => F.layer.affect.actionAndPassionCannotBeSameEffectInSameScope h d (active ad) passive⟩

theorem IV64 (R : (F.atConstitution K).ReflectionLayer)
    (T : MetaperceptionBridges (F.atConstitution K).N R.links)
    (L : BadAwarenessLink F V B)
    (h g b e : F.M.Thing) (o : F.M.Operation) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g) (own : F.N.directMindObject h b)
    (occurs : F.N.objectOccurrence b o) (subject : B.concerns h e b o) (bad : V.Bad h e) :
    ∃ i k, F.N.occurrenceRepresentedBy i b o ∧
      F.M.ideatum k = .existence (F.N.ideaMode i) ∧
      B.consciouslyUptakes h i k ∧ F.N.perceivesOccurrenceIdea h i ∧ ¬ F.N.AdequateIdea i := by
  obtain ⟨i,k,_,rep,tag,up,seen,_,_,noAdequacy⟩ :=
    F.IV64WithExactPassiveWitness K V B R T L h g b e o human finite god own occurs subject bad
  exact ⟨i,k,rep,tag,up,seen,noAdequacy⟩

theorem IV64c (R : (F.atConstitution K).ReflectionLayer)
    (T : MetaperceptionBridges (F.atConstitution K).N R.links)
    (L : BadAwarenessLink F V B)
    (h g b e : F.M.Thing) (o : F.M.Operation) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g) (own : F.N.directMindObject h b)
    (occurs : F.N.objectOccurrence b o) (subject : B.concerns h e b o)
    (allAdequate : ∀ i, F.N.perceivesOccurrenceIdea h i → F.N.AdequateIdea i) :
    ¬ V.Bad h e := by
  intro bad
  obtain ⟨i,_,_,_,_,seen,notAdequate⟩ := F.IV64 K V B R T L h g b e o human finite god own occurs subject bad
  exact notAdequate (allAdequate i seen)

end EthicaClosed.ThroughIIIAgency

namespace EthicaClosed
open EthicaPartIII

/-- Ordering complete feasible alternatives is not ordering isolated goods
or isolated evils stripped of their consequences. -/
structure FeasibleChoiceOrder (M : EthicaPartI) where
  available : M.Thing → M.Operation → TimeReference → Prop
  better : M.Thing → M.Operation → TimeReference → M.Operation → TimeReference → Prop
  judgedRelativelyGood : M.Thing → M.Operation → TimeReference → M.Operation → TimeReference → Prop
  rationallyPrefers : M.Thing → M.Operation → TimeReference → M.Operation → TimeReference → Prop
  comparisonMakesThisOptionRelativelyGood :
    ∀ h p u q v, available h p u → available h q v → better h p u q v →
      judgedRelativelyGood h p u q v
  rationallySeeksTheRelativeGood :
    ∀ h p u q v, judgedRelativelyGood h p u q v → available h p u → available h q v →
      rationallyPrefers h p u q v

namespace FeasibleChoiceOrder
variable {M : EthicaPartI}

theorem IV65 (D : FeasibleChoiceOrder M) (h : M.Thing) (p q : M.Operation) (u v : TimeReference)
    (availableP : D.available h p u) (availableQ : D.available h q v)
    (order : D.better h p u q v) : D.rationallyPrefers h p u q v :=
  D.rationallySeeksTheRelativeGood h p u q v
    (D.comparisonMakesThisOptionRelativelyGood h p u q v availableP availableQ order) availableP availableQ

structure MixedAlternative (D : FeasibleChoiceOrder M) where
  toleratesSmallEvilForGreaterGood : M.Thing → M.Operation → Prop
  acceptsSmallGoodAtGreaterCost : M.Thing → M.Operation → Prop
  completeBundleOutranksRival :
    ∀ h p q, toleratesSmallEvilForGreaterGood h p → acceptsSmallGoodAtGreaterCost h q →
      D.available h p .present → D.available h q .present → D.better h p .present q .present

theorem IV65c (D : FeasibleChoiceOrder M) (L : MixedAlternative D) (h : M.Thing)
    (acceptCost foregoCost : M.Operation)
    (p : D.available h acceptCost .present) (q : D.available h foregoCost .present)
    (accepts : L.toleratesSmallEvilForGreaterGood h acceptCost)
    (avoids : L.acceptsSmallGoodAtGreaterCost h foregoCost) :
    D.rationallyPrefers h acceptCost .present foregoCost .present :=
  D.IV65 h acceptCost foregoCost .present .present p q
    (L.completeBundleOutranksRival h acceptCost foregoCost accepts avoids p q)

end FeasibleChoiceOrder
end EthicaClosed
