import Ethica.Closed.FormalIdeas
import Ethica.PartII.TaggedIdeaModel

namespace EthicaClosed.Audit
open EthicaPartI.Audit EthicaPartII EthicaPartII.Audit

/-- Two tokens in the existing tagged carrier have the same
comprehensive content. No Part I predicate is changed. -/
def duplicateComprehensive : Vocabulary taggedBase := { taggedEpisode with
  comprehensiveIdeaOf i g := (i = (Sum.inl 0 : IdeaCoordinate) ∨ i = (Sum.inr 0 : IdeaCoordinate)) ∧ g = (0 : Nat)
  comprehensiveContent _ _ := True }

theorem duplicateContentScope : ComprehensiveContentLaws taggedExtended duplicateComprehensive where
  inActualIntellect _ _ _ := ⟨(1 : Nat),rfl,trivial⟩
  fixedScope g _ _ hg _ _ _ _ y := by
    have gz : g = (0 : Nat) := hg.1.1
    subst g
    constructor
    · intro _
      by_cases yz : y = (0 : Nat)
      · exact .inl yz
      · exact .inr ⟨yz,rfl,yz⟩
    · intro _
      trivial

/-- All registered Part I assumptions and both II.4 content
premises hold; the existence inherited from II.3 is witnessed.
This is not asserted to model the full supplemented Part II. -/
theorem uniqueContentWithoutUniqueIdea :
    (∃ P : Nat → Prop, (∃ i, duplicateComprehensive.comprehensiveIdeaOf i (0 : Nat) ∧
      duplicateComprehensive.comprehensiveContent i = P) ∧
      ∀ i, duplicateComprehensive.comprehensiveIdeaOf i (0 : Nat) →
        duplicateComprehensive.comprehensiveContent i = P) ∧
    (∃ i j, duplicateComprehensive.comprehensiveIdeaOf i (0 : Nat) ∧
      duplicateComprehensive.comprehensiveIdeaOf j (0 : Nat) ∧
      duplicateComprehensive.comprehensiveContent i = duplicateComprehensive.comprehensiveContent j ∧ i ≠ j) := by
  have first : duplicateComprehensive.comprehensiveIdeaOf (.inl 0) (0 : Nat) := ⟨.inl rfl,rfl⟩
  have second : duplicateComprehensive.comprehensiveIdeaOf (.inr 0) (0 : Nat) := ⟨.inr rfl,rfl⟩
  have all := duplicateContentScope.uniqueContent (0 : Nat) (mixedGodAt (O := Bool)) ⟨.inl 0,first⟩
  obtain ⟨P,witness,agrees⟩ := all
  exact ⟨⟨P,witness,agrees⟩,.inl 0,.inr 0,first,second,
    (agrees _ first).trans (agrees _ second).symm,fun eq => Sum.noConfusion eq⟩

/-- The model also witnesses the entire displayed II.3 result:
the representative is necessary and only inheres in the same God.
Yet no comprehensive token can be unique. -/
theorem II04CountermodelWithII03Conclusion :
    (∃ i, duplicateComprehensive.comprehensiveIdeaOf i (0 : Nat) ∧
      taggedBase.ExistsNecessarily (duplicateComprehensive.ideaMode i) ∧
      ∀ d, taggedBase.InGod d (duplicateComprehensive.ideaMode i) ↔ d = (0 : Nat)) ∧
    ¬ (∃ i, duplicateComprehensive.comprehensiveIdeaOf i (0 : Nat) ∧
      ∀ j, duplicateComprehensive.comprehensiveIdeaOf j (0 : Nat) → i = j) := by
  refine ⟨⟨.inl 0,⟨.inl rfl,rfl⟩,fun _ _ => trivial,?_⟩,?_⟩
  · intro d
    let n : Nat := d
    change ((10 : Nat) = n ∧ (10 : Nat) = 0) ∨ ((10 : Nat) ≠ 0 ∧ n = 0) ↔ n = 0
    exact ⟨fun h => h.elim (fun a => (by decide : (10 : Nat) ≠ 0) a.2 |> False.elim) (·.2),
      fun eq => .inr ⟨by decide,eq⟩⟩
  · rintro ⟨root,_,only⟩
    obtain ⟨a,b,ac,bc,_,diff⟩ := uniqueContentWithoutUniqueIdea.2
    exact diff ((only a ac).symm.trans (only b bc))

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.uniqueContentWithoutUniqueIdea

#print axioms EthicaClosed.Audit.II04CountermodelWithII03Conclusion
