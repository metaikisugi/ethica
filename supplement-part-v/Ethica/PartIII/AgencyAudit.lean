import Ethica.PartIII.Agency
import Ethica.PartII.TaggedTruthModel

namespace EthicaPartIII.Audit
open EthicaPartII.Audit

/-- The pilot Part II itself puts extension and thought on coordinate 1.
    This model cannot validate III.2's distinct attribute condition. -/
theorem taggedAttributesDoNotSeparate : ¬ Nonempty (AttrDeterminationBridges taggedEpisode) := by
  rintro ⟨rules⟩
  exact rules.b02AttributesDistinct (1 : Nat) (1 : Nat) rfl rfl rfl

/-- This refutes a proposed extension of the *pilot*, not the text.
    Its toy own-nature relation is successor only. Transporting the
    effect 105 of a formal idea-mode 104 to person 3 is not valid. -/
theorem taggedFormalEffectDoesNotTransferToPerson :
    ∀ A : Vocabulary taggedEpisode, ¬ Nonempty (AgencyBridges taggedEpisode A) := by
  intro A
  rintro ⟨bridge⟩
  let i : IdeaCoordinate := Sum.inr 4
  have qua : taggedEpisode.divineIdeaQuaMind i (3 : Nat) := ⟨.inr (.inr rfl),rfl⟩
  have ad : taggedEpisode.AdequateIdea i :=
    fun _ _ => .inl (fun e => Sum.noConfusion e)
  have effect : taggedBase.EffectFollowsFromNature (taggedEpisode.ideaMode i) (105 : Nat) :=
    .inr ⟨(by decide : (104 : Nat) ≠ 0),rfl⟩
  have move := bridge.b01EffectOfIdeaModeIsSameMentalEffect (3 : Nat) i (105 : Nat) qua effect
  have cannot : ¬ taggedBase.EffectFollowsFromNature (3 : Nat) (105 : Nat) :=
    fun h => h.elim (fun e => (by decide : (3 : Nat) ≠ 0) e.1)
      (fun e => (by decide : (105 : Nat) ≠ 4) e.2)
  exact cannot (bridge.b01SufficiencyTransfersToSameEffect (3 : Nat) i (105 : Nat) move
    (bridge.b01AdequateIdeaSufficesInMind (3 : Nat) i qua ad)).1

end EthicaPartIII.Audit
#print axioms EthicaPartIII.Audit.taggedAttributesDoNotSeparate
#print axioms EthicaPartIII.Audit.taggedFormalEffectDoesNotTransferToPerson
