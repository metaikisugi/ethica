import Ethica.Closed.BodilyAptitude
import Ethica.PartII.BodyOrganization

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency) (A : BodilyAptitudeVocabulary F)

/-- A state labels the organization of a specified body. Constituent
identifiers are not required to stay unchanged through a transition. -/
structure OrganizationalContinuityLaws (Role : Type) where
  organizationAt : F.M.Thing → F.M.Thing → Organization F.M.Thing Role
  physiologicalSignsContinue : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  formerIndividualEnds : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  retainedFormKeepsBroaderAptitude :
    ∀ b x low high, A.changesFromTo b x low high →
      Organization.SameForm (organizationAt b low) (organizationAt b high) →
      Broadens F A b low high
  changedRatioEndsFormerIndividual :
    ∀ b x high low, A.changesFromTo b x high low →
      ¬ Organization.SameRateProportions (organizationAt b high) (organizationAt b low) →
      formerIndividualEnds b high low
  lossOfFormerFormDisablesSomeOperations :
    ∀ b x high low, A.changesFromTo b x high low →
      formerIndividualEnds b high low → Broadens F A b low high

/-- Preserving the two operation sets is distinct from strict
gain. This criterion neither creates nor denies an actual change
in bodily organization. -/
theorem IV39NoStrictBroadeningWithSameOperations
    (b s t : F.M.Thing)
    (input : ∀ o, A.inputAt b s o ↔ A.inputAt b t o)
    (output : ∀ o, A.outputAt b s o ↔ A.outputAt b t o) :
    ¬ Broadens F A b s t := by
  rintro ⟨_,_,o, added | added⟩
  · exact added.2 ((input o).mpr added.1)
  · exact added.2 ((output o).mpr added.1)

theorem IV39Retained (S : F.asAgency.ConstitutionalContext)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (Y : KnowledgeRoutes F.N) (B : KnowledgeKindBridges F.N Y R E)
    (C : ThroughIIConstitution.ReflectedCertaintyLaws (F.asAgency.atConstitution S) R)
    (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
    (V : CertainUtilityLaws F S R Y C U)
    (W : BodyMotion F.N) (Q : HumanBodyVocabulary W) (L : SixBodyPostulates Q)
    (K : PerceptionBridges Q) (J : BodilyAptitudeLaws F A U Q)
    {Role : Type} (O : OrganizationalContinuityLaws F A Role)
    (h g x base kept : F.M.Thing)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (keep : ∀ b, F.N.directMindObject h b → A.changesFromTo b x base kept ∧
      Organization.SameUnion (O.organizationAt b base) (O.organizationAt b kept)) :
    F.V.evaluation.Good h x := by
  have wider b own := O.retainedFormKeepsBroaderAptitude b x base kept (keep b own).1 (keep b own).2
  obtain ⟨p,_,hp,_,up,_⟩ := F.IV38 S R E X Y B C U V A W Q L K J h g x base kept hh fh hg wider
  exact (up (keep p hp).1).1

theorem IV39 (S : F.asAgency.ConstitutionalContext)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (Y : KnowledgeRoutes F.N) (B : KnowledgeKindBridges F.N Y R E)
    (C : ThroughIIConstitution.ReflectedCertaintyLaws (F.asAgency.atConstitution S) R)
    (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
    (V : CertainUtilityLaws F S R Y C U)
    (W : BodyMotion F.N) (Q : HumanBodyVocabulary W) (L : SixBodyPostulates Q)
    (K : PerceptionBridges Q) (J : BodilyAptitudeLaws F A U Q)
    {Role : Type} (O : OrganizationalContinuityLaws F A Role)
    (h g x y base kept changed : F.M.Thing)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (keep : ∀ b, F.N.directMindObject h b → A.changesFromTo b x base kept ∧
      Organization.SameUnion (O.organizationAt b base) (O.organizationAt b kept))
    (lose : ∀ b, F.N.directMindObject h b → A.changesFromTo b y base changed ∧
      ¬ Organization.SameRateProportions (O.organizationAt b base) (O.organizationAt b changed)) :
    F.V.evaluation.Good h x ∧ F.V.evaluation.Bad h y := by
  have wider b own := O.retainedFormKeepsBroaderAptitude b x base kept (keep b own).1 (keep b own).2
  have narrower b own := O.lossOfFormerFormDisablesSomeOperations b y base changed (lose b own).1
    (O.changedRatioEndsFormerIndividual b y base changed (lose b own).1 (lose b own).2)
  obtain ⟨p,_,hp,_,up,_⟩ := F.IV38 S R E X Y B C U V A W Q L K J h g x base kept hh fh hg wider
  obtain ⟨q,_,hq,_,_,down⟩ := F.IV38 S R E X Y B C U V A W Q L K J h g y changed base hh fh hg narrower
  exact ⟨(up (keep p hp).1).1,(down (lose q hq).1).1⟩

/-- The scholium's distinction, not a biological criterion for death.
Persistence of bodily signs is carried through unchanged. -/
theorem IV39s {Role : Type} (O : OrganizationalContinuityLaws F A Role)
    (b x s t : F.M.Thing) (change : A.changesFromTo b x s t)
    (newRatio : ¬ Organization.SameRateProportions (O.organizationAt b s) (O.organizationAt b t))
    (signs : O.physiologicalSignsContinue b s t) :
    O.formerIndividualEnds b s t ∧ O.physiologicalSignsContinue b s t :=
  ⟨O.changedRatioEndsFormerIndividual b x s t change newRatio,signs⟩

end EthicaClosed.ThroughIVAgency
