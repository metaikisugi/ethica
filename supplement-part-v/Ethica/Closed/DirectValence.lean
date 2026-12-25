import Ethica.Closed.ConsciousEvaluation
import Ethica.Closed.CivicUsefulness

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (G : ScopedAgencyLaws F.affect)
  (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M)

local notation "Z" => F.asPracticalAgency G W M B

structure DirectValenceLaws (P : QualitativeParallelPower F)
    (A : ThroughIVAgency.BodilyAptitudeVocabulary Z) where
  bodilyJoy : F.M.Thing → F.M.Thing → Prop
  bodilySadness : F.M.Thing → F.M.Thing → Prop
  joyHasSupportivePower :
    ∀ e b, bodilyJoy e b → F.affect.supportsExercise e b
  sadnessHasInhibitoryPower :
    ∀ e b, bodilySadness e b → F.affect.impedesExercise e b
  directJoyRetainsAndAddsPerceptibleOperations :
    ∀ h b e i lo hi, F.N.directMindObject h b → bodilyJoy e b → P.supportsThinking i h →
      A.changesFromTo b e lo hi ∧ ThroughIVAgency.Broadens Z A b lo hi
  directSadnessLosesPerceptibleOperations :
    ∀ h b e i lo hi, F.N.directMindObject h b → bodilySadness e b → P.restrictsThinking i h →
      A.changesFromTo b e hi lo ∧ ThroughIVAgency.Broadens Z A b lo hi

theorem IV41 (S : (Z).asAgency.ConstitutionalContext)
    (T : TruthBridges F.N) (E : ErrorVocabulary F.N T) (X : ErrorBridges F.N E)
    (Y : KnowledgeRoutes F.N) (N₀ : KnowledgeKindBridges F.N Y T E)
    (C : ThroughIIConstitution.ReflectedCertaintyLaws ((Z).asAgency.atConstitution S) T)
    (U : Understanding W F.conatus M) (V : ThroughIVAgency.CertainUtilityLaws Z S T Y C U)
    (A : ThroughIVAgency.BodilyAptitudeVocabulary Z)
    (BM : BodyMotion F.N) (HB : HumanBodyVocabulary BM) (BP : SixBodyPostulates HB)
    (K : PerceptionBridges HB) (J : ThroughIVAgency.BodilyAptitudeLaws Z A U HB)
    (P : QualitativeParallelPower F) (D : DirectValenceLaws F G W M B P A)
    (h g b e lo hi : F.M.Thing) (i j : F.M.Idea)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (rj : F.M.ideatum j = .existence b) (ri : F.M.ideatum i = .existence e)
    (modification : F.affect.isBodilyModificationOf e b) (idea : F.affect.ideaOfModification i e)
    (cause : F.M.causes e (.existence b))
    (ownUnique : ∀ b', F.N.directMindObject h b' → b' = b) :
    (D.bodilyJoy e b → W.Good h e) ∧ (D.bodilySadness e b → W.Bad h e) := by
  have scope := F.III11 P h b e i j own primary rj ri modification idea cause
  constructor
  · intro joy
    obtain ⟨change,wide⟩ := D.directJoyRetainsAndAddsPerceptibleOperations h b e i lo hi own joy
      (scope.2.1 (D.joyHasSupportivePower e b joy))
    have range b' owns := (ownUnique b' owns).symm ▸ wide
    obtain ⟨d,_,hd,_,up,_⟩ := (Z).IV38 S T E X Y N₀ C U V A BM HB BP K J h g e lo hi hh fh hg range
    exact (up ((ownUnique d hd).symm ▸ change)).1
  · intro sad
    obtain ⟨change,wide⟩ := D.directSadnessLosesPerceptibleOperations h b e i lo hi own sad
      (scope.2.2 (D.sadnessHasInhibitoryPower e b sad))
    have range b' owns := (ownUnique b' owns).symm ▸ wide
    obtain ⟨d,_,hd,_,_,down⟩ := (Z).IV38 S T E X Y N₀ C U V A BM HB BP K J h g e lo hi hh fh hg range
    exact (down ((ownUnique d hd).symm ▸ change)).1

end EthicaClosed.ThroughIIIEmbodied


namespace EthicaClosed.ThroughIIIAgency
open EthicaPartII

variable (F : ThroughIIIAgency) (K : F.ConstitutionalContext)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (B : ConsciousEvaluationLaws F V)

/-- A4 concerns the actual operation. IV.8 supplies the additional
warrants for an attitude to qualify as practical evaluation. The
cause of the operation need not cause the existence of its bearer. -/
theorem IV41OperationLevelValenceAndWarrant
    (R : (F.atConstitution K).ReflectionLayer)
    (T : MetaperceptionBridges (F.atConstitution K).N R.links)
    (h g b e x : F.M.Thing) (o : F.M.Operation) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g) (own : F.N.directMindObject h b)
    (occurs : F.N.objectOccurrence b o) (subject : B.concerns h e b o)
    (source : F.M.causes x (.operation b o)) :
    F.M.dependsForKnowledge (.operation b o) x ∧
    (∃ i k, F.N.occurrenceRepresentedBy i b o ∧ F.M.ideatum k = .existence (F.N.ideaMode i) ∧
       (V.Good h e ↔ B.joyAs h b o i ∧ B.consciouslyUptakes h i k ∧ B.warrantsUtilityAttribution h e o) ∧
       (V.Bad h e ↔ B.sadnessAs h b o i ∧ B.consciouslyUptakes h i k ∧ B.warrantsObstructionAttribution h e o)) :=
  ⟨(EthicaPartI.Core.A4 (F.atConstitution K).I.val x (.operation b o) source).1,
    F.IV08 K V B R T h g b e o human finite god own occurs subject⟩

end EthicaClosed.ThroughIIIAgency
