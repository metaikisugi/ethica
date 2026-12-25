import Ethica.Closed.PracticalImages

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
  (V : ImaginedFates F A E D P R) (Q : PracticalIntent F A P R)

structure JudgmentTendencyLaws where
  judgesGood : F.M.Thing → F.M.Thing → F.M.Time → Prop
  judgesBad : F.M.Thing → F.M.Thing → F.M.Time → Prop
  seeksFromNature : F.M.Thing → F.M.Thing → F.M.Time → Prop
  avoidsFromNature : F.M.Thing → F.M.Thing → F.M.Time → Prop
  positiveJudgmentHasFeltEffectAndCause :
    ∀ h e t, judgesGood h e t → ∃ x, F.Felt A E D h x t .joy ∧ E.attributesExternally h e x t
  negativeJudgmentHasFeltEffectAndCause :
    ∀ h e t, judgesBad h e t → F.AffectiveOrientation A E D h e t .sadness
  pursuitExpressesOwnNature :
    ∀ h e t, F.conatus.SameOperativeProfile h → Q.aimsToProduce h e t → seeksFromNature h e t
  avoidanceExpressesOwnNature :
    ∀ h e t, F.conatus.SameOperativeProfile h → Q.aimsToRemove h e t → avoidsFromNature h e t

structure RemovalImagined (h b e : F.M.Thing) (t : F.M.Time) where
  rendering : F.M.Thing
  affectOfLoss : F.M.Thing
  operation : F.M.Operation
  otherBody : F.N.Body rendering
  imageAffects : A.imagination.affectAt b rendering operation t
  imageOpen : ¬ A.imagination.blocksPresence h rendering t
  depictsLossOfTarget : V.destroyedImage .exclude h e affectOfLoss t
  attribution : E.attributesExternally h rendering affectOfLoss t
  significance : Q.removalOutcome h rendering e t

include V in
theorem IV19Good (J : JudgmentTendencyLaws F A E D P R Q)
    (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (god : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (good : J.judgesGood h e t) : J.seeksFromNature h e t := by
  obtain ⟨x,joy,source⟩ := J.positiveJudgmentHasFeltEffectAndCause h e t good
  exact J.pursuitExpressesOwnNature h e t (F.persistence.III07 h finite).1
    (F.III28Promote A E D P R V Q h g b e x o t human finite god own body affects unblocked joy source)

theorem IV19 (J : JudgmentTendencyLaws F A E D P R Q)
    (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (god : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (conceivesRemoval : J.judgesBad h e t → Nonempty (RemovalImagined F A E D P R V Q h b e t)) :
    (J.judgesGood h e t → J.seeksFromNature h e t) ∧
      (J.judgesBad h e t → J.avoidsFromNature h e t) := by
  have persistence := (F.persistence.III07 h finite).1
  constructor
  · exact F.IV19Good A E D P R V Q J h g b e o t human finite god own body affects unblocked
  · intro bad
    obtain ⟨choice⟩ := conceivesRemoval bad
    have hate := J.negativeJudgmentHasFeltEffectAndCause h e t bad
    exact J.avoidanceExpressesOwnNature h e t persistence
      (F.III28Remove A E D P R V Q h g b e choice.affectOfLoss choice.rendering o choice.operation t
        human finite god own body choice.otherBody affects unblocked choice.imageAffects choice.imageOpen
        hate choice.depictsLossOfTarget choice.attribution choice.significance)

end EthicaClosed.ThroughIIIEmbodied
