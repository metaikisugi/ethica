import Ethica.Closed.FeatureAttributeSeparation

namespace EthicaOriginalLocal
open EthicaPartI EthicaPartII EthicaPartII.Audit EthicaClosed.Audit

/-- Before the change one bodily operation is available; afterward
both are. Each operation has its own actual percept of this same
body. The separately represented thinking power is not the count. -/
def localIII11Available (stage op : Bool) : Prop := stage = true ∨ op = false
def localIII11Idea (op : Bool) : IdeaCoordinate := if op then Sum.inl 3 else Sum.inl 8

def localIII11V : EthicaPartII.Vocabulary featureBase := { featureEpisode with
  occurrenceRepresentedBy := fun i b o => i = localIII11Idea o ∧ b = (4 : Nat) }

def localIII11ThinkingPower (stage : Bool) : Nat := if stage then 2 else 3

theorem localIII11DistinctPercepts {s t : Bool} (eq : localIII11Idea s = localIII11Idea t) :
    s = t := by
  cases s <;> cases t
  · rfl
  · exact False.elim ((by decide : localIII11Idea false ≠ localIII11Idea true) eq)
  · exact False.elim ((by decide : localIII11Idea true ≠ localIII11Idea false) eq)
  · rfl

theorem localIII11PerceptualCoverage :
    ∀ stage op, localIII11Available stage op →
      PerceivesBodilyOperation (N := localIII11V) (3 : Nat) (4 : Nat) op := by
  intro stage op _
  refine ⟨localIII11Idea op,⟨rfl,rfl⟩,?_⟩
  cases op
  · exact ⟨.inl rfl,rfl⟩
  · exact ⟨.inr (.inl rfl),rfl⟩

/-- CNR 3844–3845 cites II.7 or II.14. There is exact agreement of
the represented causal orders and operation-by-operation perception
coverage, even a strictly wider distinct repertoire. The body's
agency increases while thinking power decreases when neither score
is defined by the size of that repertoire. -/
theorem iii11OrderAndPerceptBreadthDoNotGivePowerDirection :
    (∀ c y : Nat, featureBase.causes c (.existence y) ↔
      localIII11V.ideaConnection (Sum.inl c) (Sum.inl y)) ∧
    featureBase.causes (4 : Nat) (.existence (8 : Nat)) ∧
    localIII11V.ideaConnection (Sum.inl 4) (Sum.inl 8) ∧
    localIII11V.directMindObject (3 : Nat) (4 : Nat) ∧
    (∀ stage op, localIII11Available stage op →
      PerceivesBodilyOperation (N := localIII11V) (3 : Nat) (4 : Nat) op) ∧
    IndividualPerceptsSeparateOperations (N := localIII11V) (3 : Nat) (4 : Nat) ∧
    localIII11Available false false ∧ ¬ localIII11Available false true ∧
    (∀ op, localIII11Available true op) ∧
    featureAffect.capacityAt (4 : Nat) false < featureAffect.capacityAt (4 : Nat) true ∧
    localIII11ThinkingPower true < localIII11ThinkingPower false := by
  refine ⟨fun _ _ => Iff.rfl,featureParallelEdgesRemainActual.2.1,
    featureParallelEdgesRemainActual.2.1,⟨rfl,rfl⟩,localIII11PerceptualCoverage,?_,
    .inr rfl,?_,fun _ => .inl rfl,?_,by decide⟩
  · intro i o p seen left right
    exact localIII11DistinctPercepts (left.1.symm.trans right.1)
  · rintro (bad | bad) <;> cases bad
  · change (4 : Nat) < 5
    decide

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iii11OrderAndPerceptBreadthDoNotGivePowerDirection
