import Ethica.Closed.DirectValence

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (G : ScopedAgencyLaws F.affect)
  (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M)

local notation "Z" => F.asPracticalAgency G W M B

structure WholeBodyValenceLaws (P : QualitativeParallelPower F)
    (A : ThroughIVAgency.BodilyAptitudeVocabulary Z)
    (D : DirectValenceLaws F G W M B P A) {Role : Type}
    (O : ThroughIVAgency.OrganizationalContinuityLaws Z A Role) where
  cheerfulness : F.M.Thing → F.M.Thing → Prop
  melancholy : F.M.Thing → F.M.Thing → Prop
  wholeBodyJoyKeepsForm :
    ∀ h b e lo hi, F.N.directMindObject h b → cheerfulness e b →
      A.changesFromTo b e lo hi ∧
        Organization.SameUnion (O.organizationAt b lo) (O.organizationAt b hi)
  melancholyPresentsBodilySadness :
    ∀ b e, melancholy e b → D.bodilySadness e b

/-- Strict inclusion of the two ranges rules out strict inclusion in
the opposite direction for those same stages. -/
theorem oppositeRangeIncreasesIncompatible
    (A : ThroughIVAgency.BodilyAptitudeVocabulary Z) (b s t : F.M.Thing)
    (gain : ThroughIVAgency.Broadens Z A b s t) :
    ¬ ThroughIVAgency.Broadens Z A b t s := by
  intro contrary
  obtain ⟨o,extra⟩ := gain.2.2
  exact extra.elim (fun x => x.2 (contrary.1 o x.1))
    (fun x => x.2 (contrary.2.1 o x.1))

theorem IV42 (S : (Z).asAgency.ConstitutionalContext)
    (T : TruthBridges F.N) (E : ErrorVocabulary F.N T) (X : ErrorBridges F.N E)
    (Y : KnowledgeRoutes F.N) (N₀ : KnowledgeKindBridges F.N Y T E)
    (C : ThroughIIConstitution.ReflectedCertaintyLaws ((Z).asAgency.atConstitution S) T)
    (U : Understanding W F.conatus M) (V : ThroughIVAgency.CertainUtilityLaws Z S T Y C U)
    (A : ThroughIVAgency.BodilyAptitudeVocabulary Z)
    (BM : BodyMotion F.N) (HB : HumanBodyVocabulary BM) (BP : SixBodyPostulates HB)
    (K : PerceptionBridges HB) (J : ThroughIVAgency.BodilyAptitudeLaws Z A U HB)
    (P : QualitativeParallelPower F) (D : DirectValenceLaws F G W M B P A)
    {Role : Type} (O : ThroughIVAgency.OrganizationalContinuityLaws Z A Role)
    (L : WholeBodyValenceLaws F G W M B P A D O)
    (h g b e lo hi : F.M.Thing) (i j : F.M.Idea)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (rj : F.M.ideatum j = .existence b) (ri : F.M.ideatum i = .existence e)
    (modification : F.affect.isBodilyModificationOf e b) (idea : F.affect.ideaOfModification i e)
    (cause : F.M.causes e (.existence b))
    (ownUnique : ∀ d, F.N.directMindObject h d → d = b) :
    (L.cheerfulness e b → W.Good h e ∧ ¬ ThroughIVAgency.Broadens Z A b hi lo) ∧
    (L.melancholy e b → W.Bad h e) := by
  constructor
  · intro joyful
    have keep := L.wholeBodyJoyKeepsForm h b e lo hi own joyful
    have all d owns := (ownUnique d owns).symm ▸ keep
    have good := ThroughIVAgency.IV39Retained Z A S T E X Y N₀ C U V BM HB BP K J O h g e lo hi hh fh hg all
    have wide := O.retainedFormKeepsBroaderAptitude b e lo hi keep.1 keep.2
    exact ⟨good,F.oppositeRangeIncreasesIncompatible G W M B A b lo hi wide⟩
  · intro melancholy
    exact (F.IV41 G W M B S T E X Y N₀ C U V A BM HB BP K J P D h g b e lo hi i j
      hh fh hg own primary rj ri modification idea cause ownUnique).2
      (L.melancholyPresentsBodilySadness b e melancholy)

end EthicaClosed.ThroughIIIEmbodied


namespace EthicaClosed.ThroughIVAgency

variable (F : ThroughIVAgency)

/-- The opposite direction is not necessarily a strict gain either.
An added input and a lost output make the two exact rosters incomparable. -/
theorem IV42MixedRangesIncomparable (A : F.BodilyAptitudeVocabulary)
    (b s t : F.M.Thing) (input output : F.M.Operation)
    (newInput : A.inputAt b t input) (missingInput : ¬ A.inputAt b s input)
    (oldOutput : A.outputAt b s output) (missingOutput : ¬ A.outputAt b t output) :
    ¬ F.Broadens A b s t ∧ ¬ F.Broadens A b t s :=
  ⟨fun gain => missingOutput (gain.2.1 output oldOutput),
   fun reverse => missingInput (reverse.1 input newInput)⟩

end EthicaClosed.ThroughIVAgency
