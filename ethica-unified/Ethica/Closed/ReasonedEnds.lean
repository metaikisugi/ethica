import Ethica.Closed.PracticalAgency
import Ethica.Closed.CommonUnderstanding
import Ethica.Closed.PassivityFoundations

namespace EthicaClosed

namespace ThroughIVVirtue
variable (F : ThroughIVVirtue)

/-- The priority reading uses nonpriority, not an identity between
profiles and independently ordered candidate ends. -/
theorem IV25FromPriority (U : EthicaPartIV.Understanding F.evaluation F.effort F.practical)
    (h e p x : F.carrier.Thing) (finite : F.carrier.FiniteDeterminate h)
    (virtue : F.evaluation.VirtuousPower h e) (persists : F.effort.effectOfPersistence h p)
    (outsideWouldPrecede : U.aimsUltimatelyOutside h e x → F.practical.priorInConception h e p) :
    ¬ U.aimsUltimatelyOutside h e x := by
  intro outside
  exact (F.IV22cForVirtue h e finite virtue).2.2.1 p persists (outsideWouldPrecede outside)

end ThroughIVVirtue

namespace ThroughIVAgency
open EthicaPartII
variable (F : ThroughIVAgency)

structure RationalEffortLaws (D : DerivationBridges F.N) where
  asAnEffortOfUnderstanding : F.M.Thing → F.M.Thing → F.M.Idea → Prop
  directsTheSameEffort :
    ∀ h e, F.V.practical.reasonDirects h e → F.V.effort.effectOfPersistence h e →
      ∃ (ps : List F.M.Idea) (i : F.M.Idea), D.followsInMind ps i h ∧ asAnEffortOfUnderstanding h e i ∧
        ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p

theorem IV26RationalEffort (K : F.asAgency.ConstitutionalContext) (D : DerivationBridges F.N)
    (L : RationalEffortLaws F D)
    (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
    (h e : F.M.Thing) (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (rational : F.V.practical.reasonDirects h e) :
    F.V.effort.effectOfPersistence h e ∧
      ∃ i, L.asAnEffortOfUnderstanding h e i ∧ U.understandsIn h i := by
  have active := F.V.practicalLaws.b24RationalOriginSufficesForThisEffect h e rational
  have virtue : F.V.evaluation.VirtuousPower h e :=
    ⟨human,F.V.practicalLaws.b23AdequateAgencySatisfiesOwnLaws h e active⟩
  have preserves := (F.V.IV22cForVirtue h e finite virtue).2.1
  obtain ⟨ps,i,derives,about,premises⟩ := L.directsTheSameEffort h e rational preserves
  obtain ⟨seen,adequate⟩ := (F.asAgency.atConstitution K).II40 D h ps i human finite.1 derives premises
  exact ⟨preserves,i,about,U.b26AdequateDerivationIsUnderstanding h i seen adequate⟩

end ThroughIVAgency
end EthicaClosed
