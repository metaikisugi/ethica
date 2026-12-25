import Ethica.Closed.RationalConcern
import Ethica.Closed.AffectiveComparisons

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV

variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
  (V : ImaginedFates F A E D P R) (U : SocialImageTransfer F A E D P R V)
  (K : ImitationConditions F A E D P R V U)
  (C : ReciprocalImages F A E D P R V U K)
  (Q : PracticalIntent F A P R) (J : DesiredAgreement F A P R Q)

/-- Observe a counterpart's love and represent the possible
agreement as a further joyful outcome, not as an already shared effect. -/
structure SameDivineGoodEpisode (h k g : F.M.Thing) (t : F.M.Time) where
  ownBody : F.M.Thing
  otherBody : F.M.Thing
  observedAffect : F.M.Thing
  operation : F.M.Operation
  own : F.N.directMindObject h ownBody
  counterpart : F.N.directMindObject k otherBody
  body : F.N.Body otherBody
  affect : A.imagination.affectAt ownBody otherBody operation t
  openPresence : ¬ A.imagination.blocksPresence h otherBody t
  similar : K.similarBodies ownBody otherBody
  neutral : K.neutralToward h otherBody t
  depicted : ∀ i, F.N.occurrenceRepresentedBy i ownBody operation →
    A.imagination.presentsAsHere h otherBody i t → K.depictsAffect h i otherBody observedAffect t .joy
  directed : ∀ i, F.N.occurrenceRepresentedBy i ownBody operation →
    A.imagination.presentsAsHere h otherBody i t → C.directsTowards h i otherBody g t .loves
  current : F.Holds A E D h g t .loves
  earlier : C.contributionSupport h g .loves F.M.actualCase
  prospective : F.M.Thing
  prospectiveAffect : F.M.Thing
  prospectiveOperation : F.M.Operation
  prospectiveBody : F.N.Body prospective
  prospectiveAppears : A.imagination.affectAt ownBody prospective prospectiveOperation t
  prospectiveOpen : ¬ A.imagination.blocksPresence h prospective t
  prospectiveJoy : F.Felt A E D h prospectiveAffect t .joy
  prospectiveSource : E.attributesExternally h prospective prospectiveAffect t
  prospectiveAgreement : J.agreeingOutcome otherBody g prospective t .loves

variable (G : ScopedAgencyLaws F.affect)
  (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M)

local notation "Z" => F.asPracticalAgency G W M B

structure SharedGoodConcernLaws
    (I : Understanding W F.conatus M) (H : ThroughIVAgency.HighestCognitionLaws Z I)
    (L : ThroughIVAgency.CommonHighestGoodLaws Z I H) where
  wantsCounterpartToEnjoy : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  sharedTargetTurnsLoveAgreementIntoConcern :
    ∀ h k g t b, F.N.directMindObject k b → L.equalEligibility h k g →
      C.freshSupport h b g .loves F.M.actualCase → J.aimsAtAgreement h b g t .loves →
      wantsCounterpartToEnjoy h k g t

theorem IV37Aliter
    (X : (Z).asAgency.ConstitutionalContext) (T : TruthBridges F.N) (EV : ErrorVocabulary F.N T)
    (ER : ErrorBridges F.N EV) (NK : KnowledgeRoutes F.N) (NB : KnowledgeKindBridges F.N NK T EV)
    (RT : ThroughIIConstitution.ReflectedCertaintyLaws ((Z).asAgency.atConstitution X) T)
    (I : Understanding W F.conatus M) (H : ThroughIVAgency.HighestCognitionLaws Z I)
    (Y : ThroughIVAgency.CertainUtilityLaws Z X T NK RT I)
    (L : ThroughIVAgency.CommonHighestGoodLaws Z I H)
    (S : SharedGoodConcernLaws F A E D P R V U K C Q J G W M B I H L)
    (BM : BodyMotion F.N) (BL : InteractionLaws BM) (AC : AffectionContent BM)
    (EQ : EssenceInvolvementBridges F.N) (CN : CommonalityVocabulary F.N)
    (CB : CommonNotionBridges F.N CN AC) (DB : DivineKnowledgeBridges F.N EQ CN AC CB)
    (h k : F.M.Thing) (t : F.M.Time) (hh : F.N.human h) (hk : F.N.human k)
    (fh : F.M.FiniteDeterminate h) (fk : F.M.FiniteDeterminate k)
    (scene : ∀ g, F.M.God g → SameDivineGoodEpisode F A E D P R V U K C Q J h k g t) :
    ∃ g, F.M.God g ∧ L.jointlyAccessible h k g ∧ S.wantsCounterpartToEnjoy h k g t := by
  obtain ⟨g,_,_,hg,_,_,joint,eligible⟩ := (Z).IV36 I H X T EV ER NK NB RT Y L BM BL AC EQ CN CB DB h k hh hk fh fk
  let x := scene g hg
  have support := (F.III31 A E D P R V U K C h g x.ownBody x.otherBody x.observedAffect g x.operation t
    .loves hh fh.1 hg x.own x.body x.affect x.openPresence x.similar x.neutral x.depicted x.directed
    x.current x.earlier).2.2
  have aim := F.III31c A E D P R V Q J h g x.ownBody x.otherBody g x.prospective x.prospectiveAffect
    x.prospectiveOperation t .loves hh fh hg x.own x.prospectiveBody x.prospectiveAppears
    x.prospectiveOpen x.prospectiveJoy x.prospectiveSource x.prospectiveAgreement
  exact ⟨g,hg,joint,S.sharedTargetTurnsLoveAgreementIntoConcern h k g t x.otherBody x.counterpart eligible support aim⟩

/-- Compare two amounts of enjoyment within the same specified desire
episode. A rank profile does not itself create a desire or identify its owner. -/
structure SharedConcernRank
    (I : Understanding W F.conatus M) (H : ThroughIVAgency.HighestCognitionLaws Z I)
    (L : ThroughIVAgency.CommonHighestGoodLaws Z I H)
    (S : SharedGoodConcernLaws F A E D P R V U K C Q J G W M B I H L)
    (X Y Zr : Type) [LT X] [LT Y] [LT Zr] where
  namesDesire : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → F.M.Thing → Prop
  rankOfDesire : F.M.Thing → F.M.Time → F.M.Thing → X → Zr
  impact : X → Y
  effort : Y → Zr
  locatesTheOtherDirectedDesire : ∀ h k g t,
    S.wantsCounterpartToEnjoy h k g t → ∃ d, namesDesire h k g t d
  enjoymentIncreasesImpact : ∀ a b, a < b → impact a < impact b
  impactIncreasesEffort : ∀ a b, a < b → effort a < effort b
  sameDesireReadsThatEffort : ∀ h k g t d v,
    namesDesire h k g t d → rankOfDesire h t d v = effort (impact v)

theorem IV37AliterRanked
    (CC : (Z).asAgency.ConstitutionalContext) (T : TruthBridges F.N) (EV : ErrorVocabulary F.N T)
    (ER : ErrorBridges F.N EV) (NK : KnowledgeRoutes F.N) (NB : KnowledgeKindBridges F.N NK T EV)
    (RT : ThroughIIConstitution.ReflectedCertaintyLaws ((Z).asAgency.atConstitution CC) T)
    (I : Understanding W F.conatus M) (H : ThroughIVAgency.HighestCognitionLaws Z I)
    (Y : ThroughIVAgency.CertainUtilityLaws Z CC T NK RT I)
    (L : ThroughIVAgency.CommonHighestGoodLaws Z I H)
    (S : SharedGoodConcernLaws F A E D P R V U K C Q J G W M B I H L)
    {X YR ZR : Type} [LT X] [LT YR] [LT ZR]
    (rank : SharedConcernRank F A E D P R V U K C Q J G W M B I H L S X YR ZR)
    (BM : BodyMotion F.N) (BL : InteractionLaws BM) (AC : AffectionContent BM)
    (EQ : EssenceInvolvementBridges F.N) (CN : CommonalityVocabulary F.N)
    (CB : CommonNotionBridges F.N CN AC) (DB : DivineKnowledgeBridges F.N EQ CN AC CB)
    (h k : F.M.Thing) (t : F.M.Time) (hh : F.N.human h) (hk : F.N.human k)
    (fh : F.M.FiniteDeterminate h) (fk : F.M.FiniteDeterminate k)
    (scene : ∀ g, F.M.God g → SameDivineGoodEpisode F A E D P R V U K C Q J h k g t) :
    ∃ g, F.M.God g ∧ L.jointlyAccessible h k g ∧ S.wantsCounterpartToEnjoy h k g t ∧
      ∃ d, rank.namesDesire h k g t d ∧
        ∀ a b, a < b → rank.rankOfDesire h t d a < rank.rankOfDesire h t d b := by
  obtain ⟨g,hg,joint,wants⟩ :=
    F.IV37Aliter A E D P R V U K C Q J G W M B CC T EV ER NK NB RT I H Y L S
      BM BL AC EQ CN CB DB h k t hh hk fh fk scene
  obtain ⟨d,same⟩ := rank.locatesTheOtherDirectedDesire h k g t wants
  refine ⟨g,hg,joint,wants,d,same,?_⟩
  intro a b strict
  rw [rank.sameDesireReadsThatEffort h k g t d a same,
    rank.sameDesireReadsThatEffort h k g t d b same]
  exact III37 rank.impact rank.effort rank.enjoymentIncreasesImpact rank.impactIncreasesEffort strict

end EthicaClosed.ThroughIIIEmbodied

#print axioms EthicaClosed.ThroughIIIEmbodied.IV37AliterRanked
