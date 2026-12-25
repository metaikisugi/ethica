import Ethica.Closed.OperativeCommonAttribute
import Ethica.Closed.ConsciousEvaluation

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII

variable (F : ThroughIVAgency)

/-- Use the original III.6 source and one actual bodily operation.
IV.8 then supplies accessed, conscious joy. The missing epistemic
condition is a warranted attribution to this source of this operation,
not certainty about any other idea or a citation to IV.D1 alone. -/
theorem IV31GoodFromConservationAndSameOccurrenceJudgment
    (K : F.asAgency.ConstitutionalContext)
    (B : ConsciousEvaluationLaws F.asAgency F.V.evaluation)
    (R : (F.asAgency.atConstitution K).ReflectionLayer)
    (T : MetaperceptionBridges (F.asAgency.atConstitution K).N R.links)
    (h g b x : F.M.Thing) (o : F.M.Operation)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (sourceFinite : F.M.FiniteDeterminate x) (god : F.M.God g)
    (hit : F.BodilyEffectWitness h b x o) (sameJudgment : B.concerns h x b o)
    (transfer : F.BodilyEffectWitness h b x o → F.V.effort.tendsToPersist x → B.raisesCapacity h b o)
    (warrant : B.warrantsUtilityAttribution h x o) :
    F.V.evaluation.Good h x ∧
      ∃ i k, F.N.occurrenceRepresentedBy i b o ∧
        F.M.ideatum k = .existence (F.N.ideaMode i) ∧ B.consciouslyUptakes h i k := by
  have gained := transfer hit (F.V.core.III06 x sourceFinite)
  obtain ⟨i,k,rep,tag,equiv,_⟩ :=
    F.asAgency.IV08 K F.V.evaluation B R T h g b x o human finite god hit.ownBody hit.occurs sameJudgment
  have profiles := (F.V.core.III07 h finite).1
  have good : F.V.evaluation.Good h x :=
    ⟨((B.preservationAndCapacity h x b o sameJudgment profiles).1).mpr gained,
      ((B.demonstratedAttribution h x b o sameJudgment).1).mpr warrant⟩
  exact ⟨good,i,k,rep,tag,(equiv.mp good).2.1⟩

end EthicaClosed.ThroughIVAgency
#print axioms EthicaClosed.ThroughIVAgency.IV31GoodFromConservationAndSameOccurrenceJudgment
