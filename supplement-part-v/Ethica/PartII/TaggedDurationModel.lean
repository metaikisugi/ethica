import Ethica.PartII.TaggedExternalScopeModel
import Ethica.PartII.II30II31

namespace EthicaPartII.Audit
open EthicaPartI.Audit

def taggedClarity : ClarityVocabulary taggedIndependentHistory where
  clearAndDistinctQuaMind _ i := i ≠ (Sum.inl 3 : IdeaCoordinate)
  carriesConclusionAbout i _ := i = (Sum.inl 3 : IdeaCoordinate)

theorem taggedConfusion : ConfusionBridges taggedParts taggedAffection taggedIndependentHistory taggedClarity where
  b28BodyAndExternalInvolvementAreConclusions := fun _ _ _ hb he => ⟨hb.1,he.1⟩
  b28ActualAffectionIncludesPartConclusions := by
    intro h b e o i hum db joint repr diverse
    exact ⟨(6 : Nat),⟨db.2,.inr (.inl rfl)⟩,repr.1⟩
  b28WholeIdeaBoundsAccessiblePartPremises := by
    intro h b p j i o primary rj part qua repr c needed available
    exact .inr (available.elim (fun h => False.elim (h.2.1 repr.1)) id)
  b28ConclusionWithoutPremiseNotClear := fun _ _ _ _ conclusion clear => clear conclusion.1

theorem taggedReflectiveAdequacy : ReflectiveAdequacyBridges taggedIndependentHistory where
  b29NecessaryBodyBasisAlsoRequiredReflectively := by
    intro h b j i k c o db tj rj rk repr needed
    have b4 : b = (4 : Nat) := db.2
    have j4 : j = (Sum.inl 4 : IdeaCoordinate) := tj.1
    subst b
    subst j
    exact .inr ⟨rfl,needed.elim id (fun h => False.elim ((by decide : (4 : Nat) ≠ 14) h.1))⟩
  b29ReflectingPreservesBodyBasisAccess := by
    intro h b j i k c o db tj rj rk repr needed available
    have i3 : i = (Sum.inl 3 : IdeaCoordinate) := repr.1
    subst i
    have k13 : k = (Sum.inl 13 : IdeaCoordinate) := existenceTag k 13 rk
    exact .inr (available.elim (fun a => False.elim (a.2.2 k13)) id)

theorem concreteOrdinaryReflectionRemainsPartial :
    ¬ AdequatelyExplains taggedIndependentHistory (Sum.inl 13 : IdeaCoordinate) (14 : Nat) ∧
    ¬ AdequatelyExplains taggedIndependentHistory (Sum.inl 3 : IdeaCoordinate) (4 : Nat) ∧
    ¬ AdequatelyExplains taggedIndependentHistory (Sum.inl 3 : IdeaCoordinate) (8 : Nat) ∧
    ¬ taggedClarity.clearAndDistinctQuaMind (3 : Nat) (Sum.inl 3 : IdeaCoordinate) := by
  obtain ⟨b,j,db,primary,each⟩ :=
    Extended.II29cForEpisode taggedExtended taggedII taggedHumanEssence taggedMindConstitution
      taggedMindPart taggedFiniteIdeas taggedOccurrences taggedMindBody taggedMotion taggedParts
      taggedPostulates taggedInteraction taggedAffection taggedIndependentHistory taggedComponentHistory
      taggedExternalHistory taggedOwnHistory taggedReflectiveAdequacy taggedClarity taggedConfusion
      (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have b4 : b = (4 : Nat) := db.2
  have j4 : j = (Sum.inl 4 : IdeaCoordinate) := primary.1
  subst b
  subst j
  exact each (8 : Nat) false (Sum.inl 3 : IdeaCoordinate) (Sum.inl 13 : IdeaCoordinate)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨.inl rfl,rfl⟩ rfl

def taggedDuration : DurationBridges taggedEpisode taggedIndependentHistory where
  relatesToDurationEnd c x := c = (show Nat from x) + 1
  finitePerspectiveOnDuration i x := i = (Sum.inl 3 : IdeaCoordinate) ∧ 4 ≤ (show Nat from x)
  b30ChainHasDurationRelevantEdgeMissingFromPerspective := by
    intro w s i l r hw dur view steps
    let x : Nat := (s 0).val.1
    let c : Nat := (s 1).val.1
    have hx : 3 ≤ x := (s 0).property.1.2.1
    have hc : 3 ≤ c := (s 1).property.1.2.1
    have d : c = 0 ∨ (3 ≤ x ∧ c = x+1) := (steps 0).2.2
    have next : c = x+1 := d.elim (fun z => by omega) And.right
    refine ⟨0,next,?_⟩
    intro available
    have eq : c = 4 := available.elim (fun h => False.elim (h.2.1 view.1)) id
    -- The model should not say a perspective knows a duration end
    -- merely because the corresponding factor is body 4.
    have bound : 4 ≤ x := view.2
    omega
  b30DurationCauseIsRequired := fun _ _ h => .inl h


theorem concreteDurationsStillUnexplained :
    (¬ AdequatelyExplains taggedIndependentHistory (Sum.inl 3 : IdeaCoordinate) (4 : Nat)) ∧
    Extended.EpistemicallyContingentInDuration taggedExtended taggedII taggedIndependentHistory
      (Sum.inl 3 : IdeaCoordinate) (8 : Nat) ∧
    (taggedBase.existsIn false (8 : Nat) ↔ taggedBase.existsIn true (8 : Nat)) := by
  obtain ⟨b,_,db,each⟩ :=
    Extended.II30 taggedExtended taggedII taggedHumanEssence taggedMindConstitution taggedMindPart
      taggedFiniteIdeas taggedOccurrences taggedMindBody taggedIndependentHistory taggedDuration
      (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  have hb : b = (4 : Nat) := db.2
  subst b
  exact ⟨each false trivial false trivial (Sum.inl 3 : IdeaCoordinate) false false
      (taggedActualDuration 4) ⟨rfl,by decide⟩,
    Extended.II31c taggedExtended taggedII taggedIndependentHistory taggedDuration (8 : Nat)
      (taggedFinite 8 (by decide)) false true trivial trivial trivial false trivial
      (Sum.inl 3 : IdeaCoordinate) false false (taggedActualDuration 8) ⟨rfl,by decide⟩⟩

end EthicaPartII.Audit
#print axioms EthicaPartII.Audit.concreteOrdinaryReflectionRemainsPartial
#print axioms EthicaPartII.Audit.concreteDurationsStillUnexplained
