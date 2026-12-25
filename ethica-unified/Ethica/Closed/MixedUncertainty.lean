import Ethica.Closed.GenerousReply

namespace EthicaClosed
open EthicaPartII EthicaPartIII EthicaPartIV

/-- A hope or fear is related to a definite uncertain event. Sharing
an event does not identify the hopeful and fearful affect tokens. -/
structure ScopedUncertainty (M : EthicaPartI) where
  hopeAbout : M.Thing → M.Thing → M.Thing → M.Time → Prop
  fearAbout : M.Thing → M.Thing → M.Thing → M.Time → Prop
  goodInItself : M.Thing → M.Thing → Prop
  hopeHasFearOfSameUncertainEvent :
    ∀ h x target t, hopeAbout h x target t → ∃ y, fearAbout h y target t

namespace ThroughIIIEmbodied
variable (F : ThroughIIIEmbodied) (G : ScopedAgencyLaws F.affect)
  (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M)
local notation "Z" => F.asPracticalAgency G W M B

structure FearSadnessEpisode (h e : F.M.Thing) where
  body : F.M.Thing
  lower : F.M.Thing
  higher : F.M.Thing
  idea : F.M.Idea
  primary : F.M.Idea
  owns : F.N.directMindObject h body
  primaryOf : F.N.primaryIdeaFor primary h
  primaryTag : F.M.ideatum primary = .existence body
  ideaTag : F.M.ideatum idea = .existence e
  modification : F.affect.isBodilyModificationOf e body
  about : F.affect.ideaOfModification idea e
  cause : F.M.causes e (.existence body)
  sameOwnBody : ∀ d, F.N.directMindObject h d → d = body

structure UncertainValenceLaws (P : QualitativeParallelPower F)
    (A : ThroughIVAgency.BodilyAptitudeVocabulary Z) (D : DirectValenceLaws F G W M B P A)
    (Q : ScopedUncertainty F.M) where
  fearHasSadnessInItsOwnEpisode :
    ∀ h e target t, Q.fearAbout h e target t →
      ∃ s : FearSadnessEpisode F h e, D.bodilySadness e s.body
  directFearHarmPrecludesGoodInItself :
    ∀ h e target t, Q.fearAbout h e target t → W.Bad h e → ¬ Q.goodInItself h e
  sameFearPrecludesHopeAsPureGood :
    ∀ h x y target t, Q.hopeAbout h x target t → Q.fearAbout h y target t →
      W.Bad h y → ¬ Q.goodInItself h x

theorem IV47 (S : (Z).asAgency.ConstitutionalContext)
    (T : TruthBridges F.N) (E : ErrorVocabulary F.N T) (X : ErrorBridges F.N E)
    (Y : KnowledgeRoutes F.N) (N₀ : KnowledgeKindBridges F.N Y T E)
    (C : ThroughIIConstitution.ReflectedCertaintyLaws ((Z).asAgency.atConstitution S) T)
    (U : Understanding W F.conatus M) (V : ThroughIVAgency.CertainUtilityLaws Z S T Y C U)
    (A : ThroughIVAgency.BodilyAptitudeVocabulary Z)
    (BM : BodyMotion F.N) (HB : HumanBodyVocabulary BM) (BP : SixBodyPostulates HB)
    (K : PerceptionBridges HB) (J : ThroughIVAgency.BodilyAptitudeLaws Z A U HB)
    (P : QualitativeParallelPower F) (D : DirectValenceLaws F G W M B P A)
    (Q : ScopedUncertainty F.M) (L : UncertainValenceLaws F G W M B P A D Q)
    (h g x target : F.M.Thing) (t : F.M.Time)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g) :
    (Q.fearAbout h x target t → W.Bad h x ∧ ¬ Q.goodInItself h x) ∧
      (Q.hopeAbout h x target t →
        ¬ Q.goodInItself h x ∧ ∃ y, Q.fearAbout h y target t ∧ W.Bad h y) := by
  have fearHarms (e : F.M.Thing) (fear : Q.fearAbout h e target t) : W.Bad h e := by
    obtain ⟨s,sad⟩ := L.fearHasSadnessInItsOwnEpisode h e target t fear
    exact (F.IV41 G W M B S T E X Y N₀ C U V A BM HB BP K J P D
      h g s.body e s.lower s.higher s.idea s.primary hh fh hg s.owns s.primaryOf
      s.primaryTag s.ideaTag s.modification s.about s.cause s.sameOwnBody).2 sad
  constructor
  · intro fear
    exact ⟨fearHarms x fear,L.directFearHarmPrecludesGoodInItself h x target t fear (fearHarms x fear)⟩
  · intro hope
    obtain ⟨y,fear⟩ := Q.hopeHasFearOfSameUncertainEvent h x target t hope
    exact ⟨L.sameFearPrecludesHopeAsPureGood h x y target t hope fear (fearHarms y fear),
      y,fear,fearHarms y fear⟩

end ThroughIIIEmbodied

namespace ThroughIVAgency
variable (F : ThroughIVAgency) (S : F.asAgency.ConstitutionalContext)
  (A : BodilyAptitudeVocabulary F) (P : QualitativeExternalPower F.asAgency F.V.evaluation)
  (L : DependenceAtEffect F.asAgency) (H : (F.asAgency.atConstitution S).AffectionLayer)
  (B : PassionStrengthLaws F.asAgency S H F.V.evaluation P L)
  (C : CounterPassionLaws F.asAgency S H F.V.evaluation P L B)
  (D : LocalPleasureLaws F S A P L H B C)

theorem IV47Indirect (Q : ScopedUncertainty F.M)
    (w : F.M.Case) (h e g target : F.M.Thing) (t : F.M.Time)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (entry : B.inCase w h e) (passive : F.V.core.affect.Suffers h e)
    (pleasure : D.localizedPleasure w h e) (suppression : C.checked w h e ∨ C.removed w h e)
    (identifiesCounter : ∀ i z, C.fromBodilyIdea w h i z →
      C.affectOpposite w h z e → C.affectStronger w h z e → D.painInThisCase w h z)
    (sameFear : ∀ z, D.painInThisCase w h z → D.recoveredCapacity w h z e →
      Q.fearAbout h z target t) :
    ∃ z, Q.fearAbout h z target t ∧ D.indirectlyUseful w h z e := by
  obtain ⟨z,pain,recovered,useful⟩ :=
    F.IV43Pain S A P L H B C D w h e g hh fh hg entry passive pleasure suppression identifiesCounter
  exact ⟨z,sameFear z pain recovered,useful⟩
/-- This indirect reading names a recovered input and identifies
the qualifying pain as fear at the given event and date. It makes
no claim of intrinsic goodness or of identifying hope with fear. -/
theorem IV47IndirectWithNamedInput (Q : ScopedUncertainty F.M)
    (w : F.M.Case) (h e g target b lo hi : F.M.Thing) (t : F.M.Time) (o : F.M.Operation)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (entry : B.inCase w h e) (passive : F.V.core.affect.Suffers h e)
    (pleasure : D.localizedPleasure w h e) (suppression : C.checked w h e ∨ C.removed w h e)
    (identifiesCounter : ∀ i z, C.fromBodilyIdea w h i z →
      C.affectOpposite w h z e → C.affectStronger w h z e → D.painInThisCase w h z)
    (trace : ∀ z, D.painInThisCase w h z → D.recoveredCapacity w h z e →
      A.changesFromTo b z lo hi ∧ F.NamedInputRecovered A b lo hi o)
    (sameFear : ∀ z, D.painInThisCase w h z → A.changesFromTo b z lo hi → Q.fearAbout h z target t) :
    ∃ z, Q.fearAbout h z target t ∧ D.indirectlyUseful w h z e ∧ F.NamedInputRecovered A b lo hi o := by
  obtain ⟨z,pain,useful,_,change,input⟩ := F.IV43PainWithNamedInput S A P L H B C D
    w h e g b lo hi o hh fh hg own entry passive pleasure suppression identifiesCounter trace
  exact ⟨z,sameFear z pain change,useful,input⟩

end ThroughIVAgency

end EthicaClosed
