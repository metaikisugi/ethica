import Ethica.Closed.BiasedEsteem

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (G : ScopedAgencyLaws F.affect)
  (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M)

structure AidWithoutPityLaws (L : EthicaPartIV.Agreement W F.conatus)
    (U : Understanding W F.conatus M) (N : ThroughIVAgency.RationalConcernLaws (F.asPracticalAgency G W M B) L U)
    (P : QualitativeParallelPower F) (A : ThroughIVAgency.BodilyAptitudeVocabulary (F.asPracticalAgency G W M B))
    (D : DirectValenceLaws F G W M B P A) where
  pityFor : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  thisGoodRelieves : F.M.Thing → F.M.Thing → Prop
  rationalAidMotiveSufficient : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  strivesNotToBeMovedByPity : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  pityHasOwnSadnessEpisode :
    ∀ h k e, pityFor h k e → ∃ s : FearSadnessEpisode F h e, D.bodilySadness e s.body
  aidMotiveDoesNotRequirePityForThisEnd :
    ∀ h k x, thisGoodRelieves k x → N.wantsOther h k x → rationalAidMotiveSufficient h k x
  avoidsSadMotiveWhenAidHasRationalGround :
    ∀ h k e x q, pityFor h k e → W.Bad h e → rationalAidMotiveSufficient h k x →
      M.reasonDirects h q → strivesNotToBeMovedByPity h k e

section
variable (S : ((F.asPracticalAgency G W M B)).asAgency.ConstitutionalContext)
  (T : TruthBridges F.N) (E : ErrorVocabulary F.N T) (X : ErrorBridges F.N E)
  (Y : KnowledgeRoutes F.N) (N₀ : KnowledgeKindBridges F.N Y T E)
  (C : ThroughIIConstitution.ReflectedCertaintyLaws (((F.asPracticalAgency G W M B)).asAgency.atConstitution S) T)
  (L : EthicaPartIV.Agreement W F.conatus)
  (U : Understanding W F.conatus M) (V : ThroughIVAgency.CertainUtilityLaws (F.asPracticalAgency G W M B) S T Y C U)
  (A : ThroughIVAgency.BodilyAptitudeVocabulary (F.asPracticalAgency G W M B))
  (BM : BodyMotion F.N) (HB : HumanBodyVocabulary BM) (BP : SixBodyPostulates HB)
  (K : PerceptionBridges HB) (J : ThroughIVAgency.BodilyAptitudeLaws (F.asPracticalAgency G W M B) A U HB)
  (P : QualitativeParallelPower F) (D : DirectValenceLaws F G W M B P A)
  (DV : DerivationBridges F.N) (RL : ThroughIVAgency.RationalEffortLaws (F.asPracticalAgency G W M B) DV)
  (RC : ThroughIVAgency.RationalConcernLaws (F.asPracticalAgency G W M B) L U)
  (K₀ : AidWithoutPityLaws F G W M B L U RC P A D)
include S DV RL
theorem IV50RationalAidMotiveAtNamedEnd (h k g x q : F.M.Thing) (o : F.M.Operation)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (goal : K₀.thisGoodRelieves k x)
    (reason : M.reasonDirects h q) (agrees : L.agrees h k o)
    (aim : RC.goodIsEndOfEffort h x q) (wants : RC.wantsSelf h x) :
    K₀.rationalAidMotiveSufficient h k x := by
  have beneficent := (ThroughIVAgency.IV37 (F.asPracticalAgency G W M B) L U S DV RL RC
    g h k x q o hg hh fh reason agrees aim wants).1
  exact K₀.aidMotiveDoesNotRequirePityForThisEnd h k x goal beneficent

include T E X Y N₀ C V BM BP K J DV RL

theorem IV50 (h k g e x q : F.M.Thing) (o : F.M.Operation)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (pity : K₀.pityFor h k e) (goal : K₀.thisGoodRelieves k x)
    (reason : M.reasonDirects h q) (agrees : L.agrees h k o)
    (aim : RC.goodIsEndOfEffort h x q) (wants : RC.wantsSelf h x) :
    W.Bad h e ∧ K₀.rationalAidMotiveSufficient h k x := by
  obtain ⟨sep,sad⟩ := K₀.pityHasOwnSadnessEpisode h k e pity
  have bad := (F.IV41 G W M B S T E X Y N₀ C U V A BM HB BP K J P D
    h g sep.body e sep.lower sep.higher sep.idea sep.primary hh fh hg sep.owns sep.primaryOf
    sep.primaryTag sep.ideaTag sep.modification sep.about sep.cause sep.sameOwnBody).2 sad
  exact ⟨bad,F.IV50RationalAidMotiveAtNamedEnd G W M B S L U A P D DV RL RC K₀
    h k g x q o hh fh hg goal reason agrees aim wants⟩

theorem IV50c (h k g e x q : F.M.Thing) (o : F.M.Operation)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (pity : K₀.pityFor h k e) (goal : K₀.thisGoodRelieves k x)
    (reason : M.reasonDirects h q) (agrees : L.agrees h k o)
    (aim : RC.goodIsEndOfEffort h x q) (wants : RC.wantsSelf h x) :
    K₀.strivesNotToBeMovedByPity h k e := by
  obtain ⟨bad,aid⟩ := F.IV50 G W M B S T E X Y N₀ C L U V A BM HB BP K J P D DV RL RC K₀
    h k g e x q o hh fh hg pity goal reason agrees aim wants
  exact K₀.avoidsSadMotiveWhenAidHasRationalGround h k e x q pity bad aid reason

end
end EthicaClosed.ThroughIIIEmbodied
