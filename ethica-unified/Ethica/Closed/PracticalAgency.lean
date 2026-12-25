import Ethica.Closed.PracticalConsequences
import Ethica.Closed.ScopedAgency

namespace EthicaClosed

/-- Practical and cognitive explanations use the identical finite
subject, affect and conatus structures. -/
structure ThroughIVAgency extends ThroughIVVirtue where
  agency : ScopedAgencyLaws toThroughIVVirtue.core.affect
  individuals : EthicaPartII.HumanEssenceBridges toThroughIVVirtue.core.toThroughII.II.val.val
  constitution : EthicaPartII.MindConstitutionBridges toThroughIVVirtue.core.toThroughII.II.val.val
  mentalPart : EthicaPartII.MindPartBridges toThroughIVVirtue.core.toThroughII.II.val.val

namespace ThroughIVAgency
variable (F : ThroughIVAgency)
abbrev V := F.toThroughIVVirtue
abbrev M := F.V.carrier
abbrev N := F.V.core.toThroughII.II.val.val

def asAgency : ThroughIIIAgency :=
  ⟨F.V.core,F.agency,F.individuals,F.constitution,F.mentalPart⟩

theorem IV23 (h e : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seen : F.N.perceivesOccurrenceIdea h i) (source : F.agency.causedThroughIdea h i e) :
    (¬ F.N.AdequateIdea i → ¬ F.V.evaluation.VirtuousPower h e) ∧
    (F.N.AdequateIdea i → F.V.evaluation.VirtuousPower h e) := by
  obtain ⟨act,passive⟩ := (F.asAgency.III01 h i human actual seen).2 e source
  exact ⟨fun bad virtue => F.V.practicalLaws.b23PartialEffectNotThroughOwnLaws h e
      (passive bad) virtue.2.2,
    fun good => ⟨human,F.V.practicalLaws.b23AdequateAgencySatisfiesOwnLaws h e (act good)⟩⟩

/-- On a specified idea-origin episode of the same person, link
IV.23 to IV.24 without identifying every cause of the episode with
this idea or every rational judgement with a bodily operation. -/
theorem IV24FromIdea (h e : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (seen : F.N.perceivesOccurrenceIdea h i) (source : F.agency.causedThroughIdea h i e) :
    F.N.AdequateIdea i ↔
      (F.V.practical.reasonDirects h e ∧ F.V.practical.livedThroughOwnPower h e ∧
        F.V.practical.preservesThroughOwnPower h e ∧ F.V.practical.properUtilityBasis h e) := by
  obtain ⟨noVirtue,virtue⟩ := F.IV23 h e i human finite.1 seen source
  exact (Iff.intro virtue (fun v => Classical.byContradiction (fun bad => noVirtue bad v))).trans
    (F.V.IV24 h e finite human)

end ThroughIVAgency
end EthicaClosed
#print axioms EthicaClosed.ThroughIVAgency.IV23
#print axioms EthicaClosed.ThroughIVAgency.IV24FromIdea
