import Ethica.Closed.AidWithoutPity

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (G : ScopedAgencyLaws F.affect)
  (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M)
local notation "Z" => F.asPracticalAgency G W M B

structure ObservedBeneficence where
  benefitsRecipient : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  seesBenefit : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop

/-- Affect definition 19 retains three roles and the precise external
cause of the joy, rather than identifying the helper with the recipient. -/
def FavorFor (J : ObservedBeneficence F)
    (h k r x e : F.M.Thing) (t : F.M.Time) : Prop :=
  k ≠ r ∧ J.benefitsRecipient k r x t ∧ F.Felt A E D h e t .joy ∧ E.attributesExternally h k e t

/-- The observer's joy must be the very effect of the adequate
idea. Attribution to the helper is a separate premise of IV51. -/
theorem IV51ActiveAtSameReasonEffect (S : (Z).asAgency.ConstitutionalContext)
    (T : TruthBridges F.N) (EV : ErrorVocabulary F.N T) (X : ErrorBridges F.N EV)
    (Y : KnowledgeRoutes F.N) (N₀ : KnowledgeKindBridges F.N Y T EV)
    (h e : F.M.Thing) (i : F.M.Idea)
    (hh : F.N.human h) (actual : F.M.Exists h)
    (reason : IsKind F.N Y h i .second) (sameEffect : G.causedThroughIdea h i e) :
    F.affect.Acts h e ∧ F.M.isTrueIdea i := by
  let K := (Z).asAgency.atConstitution S
  have truth := (K.II41 T EV X Y N₀ h hh actual i).2 (.inl reason)
  obtain ⟨seen,adequate,_⟩ := N₀.b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea h i (.inl reason)
  have active := (((Z).asAgency.III01 h i hh actual seen).2 e sameEffect).1 adequate
  exact ⟨active,truth⟩

theorem IV51 (S : (Z).asAgency.ConstitutionalContext)
    (T : TruthBridges F.N) (EV : ErrorVocabulary F.N T) (X : ErrorBridges F.N EV)
    (Y : KnowledgeRoutes F.N) (N₀ : KnowledgeKindBridges F.N Y T EV)
    (J : ObservedBeneficence F) (h k r x e : F.M.Thing) (t : F.M.Time) (i : F.M.Idea)
    (hh : F.N.human h) (actual : F.M.Exists h)
    (other : k ≠ r) (benefits : J.benefitsRecipient k r x t)
    (reason : IsKind F.N Y h i .second)
    (sameEffect : G.causedThroughIdea h i e)
    (joy : F.Felt A E D h e t .joy) (cause : E.attributesExternally h k e t) :
    FavorFor F A E D J h k r x e t ∧ F.affect.Acts h e ∧ F.M.isTrueIdea i := by
  exact ⟨⟨other,benefits,joy,cause⟩,
    F.IV51ActiveAtSameReasonEffect G W M B S T EV X Y N₀ h e i hh actual reason sameEffect⟩

structure FavorFromSharedAimLaws (L : EthicaPartIV.Agreement W F.conatus)
    (U : Understanding W F.conatus M) (J : ThroughIVAgency.RationalConcernLaws Z L U)
    (O : ObservedBeneficence F) where
  sustainsThisEffort : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  observedBeneficenceSupportsSameEffort :
    ∀ h k r x q t, J.wantsOther h r x → J.goodIsEndOfEffort h x q →
      O.benefitsRecipient k r x t → O.seesBenefit h k r x t →
      sustainsThisEffort h k x q t
  supportDoesBringJoyAttributedToThisBenefactor :
    ∀ h k x q t, sustainsThisEffort h k x q t →
      ∃ e, F.Felt A E D h e t .joy ∧ E.attributesExternally h k e t

theorem IV51Aliter (S : (Z).asAgency.ConstitutionalContext)
    (L : EthicaPartIV.Agreement W F.conatus) (U : Understanding W F.conatus M)
    (DV : DerivationBridges F.N) (Q : ThroughIVAgency.RationalEffortLaws Z DV)
    (J : ThroughIVAgency.RationalConcernLaws Z L U)
    (O : ObservedBeneficence F) (C : FavorFromSharedAimLaws F A E D G W M B L U J O)
    (h k r x q g : F.M.Thing) (t : F.M.Time) (o : F.M.Operation)
    (hh : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (reason : M.reasonDirects h q) (agreement : L.agrees h r o)
    (endOf : J.goodIsEndOfEffort h x q) (self : J.wantsSelf h x)
    (other : k ≠ r) (benefits : O.benefitsRecipient k r x t) (sees : O.seesBenefit h k r x t) :
    ∃ e, FavorFor F A E D O h k r x e t ∧ C.sustainsThisEffort h k x q t := by
  have forOther := (ThroughIVAgency.IV37 Z L U S DV Q J g h r x q o hg hh finite reason agreement endOf self).1
  have supports := C.observedBeneficenceSupportsSameEffort h k r x q t forOther endOf benefits sees
  obtain ⟨e,joy,source⟩ := C.supportDoesBringJoyAttributedToThisBenefactor h k x q t supports
  exact ⟨e,⟨other,benefits,joy,source⟩,supports⟩

end EthicaClosed.ThroughIIIEmbodied
