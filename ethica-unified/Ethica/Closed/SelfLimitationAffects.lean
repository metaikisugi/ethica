import Ethica.Closed.RationalSelfSatisfaction
import Ethica.Closed.ActiveAffectAudit

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M)

/-- Keep the causal source of the sadness as an explicit part of
affect definition 26, not just any perception of a limit. -/
structure HumilityVocabulary (X : SelectiveEffort F A E D) where
  sadnessFromOwnImpotence : F.M.Thing → F.M.Thing → F.M.Time → Prop

def HumilityAt (X : SelectiveEffort F A E D) (J : HumilityVocabulary F A E D X)
    (h x : F.M.Thing) (t : F.M.Time) : Prop :=
  X.imagesImpotence h x t ∧ J.sadnessFromOwnImpotence h x t ∧ F.Felt A E D h x t .sadness

include B in
theorem noVirtueOrReasonInThisSadEffect (Q : SadnessInScope F A E D)
    (h x : F.M.Thing) (t : F.M.Time) (sad : F.Felt A E D h x t .sadness) :
    F.affect.Suffers h x ∧ ¬ W.VirtuousPower h x ∧ ¬ M.reasonDirects h x := by
  have pass := Q.b59ThisSadnessIsPassive h x t sad
  refine ⟨pass,fun virt => B.b23PartialEffectNotThroughOwnLaws h x pass virt.2.2,?_⟩
  intro rat
  have kind := F.III59 A E D Q h x t .sadness sad
    (B.b24RationalOriginSufficesForThisEffect h x rat)
  rcases kind with impossible | impossible <;> cases impossible

include B in
theorem IV53 (Q : SadnessInScope F A E D)
    (X : SelectiveEffort F A E D) (J : HumilityVocabulary F A E D X)
    (h x : F.M.Thing) (t : F.M.Time) (finite : F.M.FiniteDeterminate h)
    (humility : HumilityAt F A E D X J h x t) :
    F.affect.Suffers h x ∧ ¬ W.VirtuousPower h x ∧ ¬ M.reasonDirects h x ∧
      ∃ q, X.affirmsOwnPower h q t ∧ X.blocksOwnEffort h q x t := by
  obtain ⟨q,_,affirmed,blocked,_⟩ := F.III55 A E D X h x t finite humility.1
  obtain ⟨pass,noVirt,noReason⟩ := noVirtueOrReasonInThisSadEffect F A E D W M B Q h x t humility.2.2
  exact ⟨pass,noVirt,noReason,q,affirmed,blocked⟩

structure RemorseVocabulary where
  believesOwnFreeDecree : F.M.Thing → F.M.Thing → F.M.Time → Prop
  sadnessAtThisDeed : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  ledToDeedByDisorderedDesire : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop

def RemorseAt (J : RemorseVocabulary F) (h deed x : F.M.Thing) (t : F.M.Time) : Prop :=
  J.believesOwnFreeDecree h deed t ∧ J.sadnessAtThisDeed h deed x t ∧
    F.Felt A E D h x t .sadness

structure EarlierDesireBridge (J : RemorseVocabulary F) where
  earlier : F.M.Time → F.M.Time → Prop
  earlierDisorderedDesireForThisDeed :
    ∀ h deed x t, RemorseAt F A E D J h deed x t →
      ∃ q u, earlier u t ∧ E.Desire h q u ∧
        J.ledToDeedByDisorderedDesire h deed q u ∧ F.affect.Suffers h q

include B in
theorem IV54 (Q : SadnessInScope F A E D) (J : RemorseVocabulary F)
    (L : EarlierDesireBridge F A E D J)
    (h deed x : F.M.Thing) (t : F.M.Time) (remorse : RemorseAt F A E D J h deed x t) :
    F.affect.Suffers h x ∧ ¬ W.VirtuousPower h x ∧ ¬ M.reasonDirects h x ∧
      ∃ q u, L.earlier u t ∧ E.Desire h q u ∧
        J.ledToDeedByDisorderedDesire h deed q u ∧ F.affect.Suffers h q := by
  obtain ⟨pass,noVirt,noReason⟩ := noVirtueOrReasonInThisSadEffect F A E D W M B Q h x t remorse.2.2
  exact ⟨pass,noVirt,noReason,L.earlierDisorderedDesireForThisDeed h deed x t remorse⟩

include B in
/-- IV.53's denial of virtue and IV.54's denial of rational origin
can be obtained from the conclusion of III.59 even when the
stronger claim that the sadness is a passion is not available. -/
theorem noVirtueOrReasonFromIII59Conclusion
    (conclusion : ∀ h x t k, F.ImitatedFeeling A E D h x t k → F.affect.Acts h x →
      k = .joy ∨ k = .desire)
    (h x : F.M.Thing) (t : F.M.Time) (sad : F.Felt A E D h x t .sadness) :
    ¬ W.VirtuousPower h x ∧ ¬ M.reasonDirects h x := by
  have inactive := (F.III59IffExcludesActiveSadness A E D).mp conclusion h x t sad
  exact ⟨fun virtue => inactive (B.b24VirtueGivesAgency h x virtue),
    fun reason => inactive (B.b24RationalOriginSufficesForThisEffect h x reason)⟩

end EthicaClosed.ThroughIIIEmbodied

#print axioms EthicaClosed.ThroughIIIEmbodied.noVirtueOrReasonFromIII59Conclusion
