namespace EthicaOriginalLocal

inductive II41Kind where
  | imagination | reason | intuition
  deriving DecidableEq

theorem ii41ClassificationAndEarlierResultsSuffice {A : Type}
    (kind : A → II41Kind) (adequate trueIdea error : A → Prop)
    (classification : ∀ i, kind i ≠ .imagination ↔ adequate i)
    (ii34 : ∀ i, adequate i → trueIdea i)
    (ii35 : ∀ i, error i → ¬ adequate i) :
    (∀ i, error i → kind i = .imagination) ∧
    (∀ i, kind i ≠ .imagination → trueIdea i) := by
  refine ⟨?_,fun i h => ii34 i ((classification i).mp h)⟩
  intro i hi
  cases e : kind i with
  | imagination => rfl
  | reason => exact False.elim (ii35 i hi ((classification i).mp (fun x => II41Kind.noConfusion (e.symm.trans x))))
  | intuition => exact False.elim (ii35 i hi ((classification i).mp (fun x => II41Kind.noConfusion (e.symm.trans x))))

/-- First coordinate has a genuinely adequate object-level idea; the
    second has the distinct object-level and discriminating capacities.
    Necessity of adequate knowledge does not supply the capacity to judge. -/
def ii42CognizesAdequately (_ : Bool) : Prop := True
def ii42DiscriminatesTrueFalse (subj : Bool) : Prop := subj = true
theorem ii42NecessaryAdequacyDoesNotSufficeForDiscrimination :
    (∀ s, ii42DiscriminatesTrueFalse s → ii42CognizesAdequately s) ∧
    ii42CognizesAdequately false ∧ ¬ ii42DiscriminatesTrueFalse false ∧
    ii42CognizesAdequately true ∧ ii42DiscriminatesTrueFalse true :=
  ⟨fun _ _ => trivial,trivial,Bool.noConfusion,trivial,rfl⟩

end EthicaOriginalLocal
#print axioms EthicaOriginalLocal.ii41ClassificationAndEarlierResultsSuffice
#print axioms EthicaOriginalLocal.ii42NecessaryAdequacyDoesNotSufficeForDiscrimination
