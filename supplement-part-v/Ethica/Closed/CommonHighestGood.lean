import Ethica.Closed.RationalAgreement
import Ethica.Closed.DivineKnowledgeAndVolition

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency)
  (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
  (H : HighestCognitionLaws F U)

/-- The adequate feature idea and the witness of highest good need
not be the same token; they must concern the same God. -/
def HighestGoodAt (h g : F.M.Thing) (i : F.M.Idea) : Prop :=
  F.M.ideatum i = .existence g ∧ F.V.evaluation.Good h (F.N.ideaMode i) ∧
  ∀ x, F.V.evaluation.Good h x → H.goodAtMost h x (F.N.ideaMode i)

structure CommonHighestGoodLaws where
  jointlyAccessible : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  equalEligibility : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  sharedDivineFeatureAdmitsNonRivalAccess :
    ∀ (W : BodyMotion F.N) (C₀ : AffectionContent W) (Q : EssenceInvolvementBridges F.N)
      (S : CommonalityVocabulary F.N) (N₀ : CommonNotionBridges F.N S C₀)
      (D : DivineKnowledgeBridges F.N Q S C₀ N₀) h k g i j,
      F.M.God g → F.N.human h → F.N.human k →
      N₀.isIdeaOfFeature i (D.divineEssenceFeature g) → N₀.isIdeaOfFeature j (D.divineEssenceFeature g) →
      F.N.perceivesOccurrenceIdea h i → F.N.perceivesOccurrenceIdea k j →
      F.N.AdequateIdea i → F.N.AdequateIdea j → jointlyAccessible h k g
  nonRivalAccessToThisHighestGoodGivesEqualEligibility :
    ∀ h k g i j, HighestGoodAt F U H h g i → HighestGoodAt F U H k g j →
      jointlyAccessible h k g → equalEligibility h k g

theorem IV36 (A : F.asAgency.ConstitutionalContext)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (K : KnowledgeRoutes F.N) (B : KnowledgeKindBridges F.N K R E)
    (C : ThroughIIConstitution.ReflectedCertaintyLaws (F.asAgency.atConstitution A) R)
    (L : CertainUtilityLaws F A R K C U) (P : CommonHighestGoodLaws F U H)
    (W : BodyMotion F.N) (I : InteractionLaws W) (C₀ : AffectionContent W)
    (Q : EssenceInvolvementBridges F.N) (S : CommonalityVocabulary F.N)
    (N₀ : CommonNotionBridges F.N S C₀) (D : DivineKnowledgeBridges F.N Q S C₀ N₀)
    (h k : F.M.Thing) (hh : F.N.human h) (hk : F.N.human k)
    (fh : F.M.FiniteDeterminate h) (fk : F.M.FiniteDeterminate k) :
    ∃ g i j, F.M.God g ∧ HighestGoodAt F U H h g i ∧ HighestGoodAt F U H k g j ∧
      P.jointlyAccessible h k g ∧ P.equalEligibility h k g := by
  obtain ⟨g,i,_,hg,ti,gi,_,_,topi,_⟩ := F.IV28 A R E X K B C U L H h hh fh
  obtain ⟨d,j,_,hd,tj,gj,_,_,topj,_⟩ := F.IV28 A R E X K B C U L H k hk fk
  let T := F.V.core.toThroughII.I
  obtain ⟨_,_,_,uniq⟩ := EthicaPartI.Extended.I14c1 T
  have actual := T.property.b13ActualCaseAdmissible
  have eq := (uniq d (EthicaPartI.Extended.I11GivenCandidate T d hd _ actual) hd.1).trans
    (uniq g (EthicaPartI.Extended.I11GivenCandidate T g hg _ actual) hg.1).symm
  let Y := F.asAgency.atConstitution A
  obtain ⟨_,_,_,_,_,u,_,_,_,_,_,_,uf,us,ua⟩ := Y.II47 W I C₀ Q S N₀ D h g hh fh.1 hg
  obtain ⟨_,_,_,_,_,v,_,_,_,_,_,_,vf,vs,va⟩ := Y.II47 W I C₀ Q S N₀ D k g hk fk.1 hg
  have hi : HighestGoodAt F U H h g i := ⟨ti,gi,topi⟩
  have kj : HighestGoodAt F U H k g j := ⟨eq ▸ tj,gj,topj⟩
  have together := P.sharedDivineFeatureAdmitsNonRivalAccess W C₀ Q S N₀ D h k g u v hg hh hk uf vf us vs ua va
  exact ⟨g,i,j,hg,hi,kj,together,P.nonRivalAccessToThisHighestGoodGivesEqualEligibility h k g i j hi kj together⟩

end EthicaClosed.ThroughIVAgency
