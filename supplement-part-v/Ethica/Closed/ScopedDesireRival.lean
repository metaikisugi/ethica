import Ethica.Closed.CompetingDesire

namespace EthicaClosed.ThroughIIIAgency
variable (F : ThroughIIIAgency)

-- The passive origin, rival desire, and practical end are separate.
structure SameCaseDesireCompetition (Rival : Type) where
  bornFrom : F.M.Case → F.M.Thing → F.M.Thing → Rival → F.M.Time → Prop
  rivalSeeks : F.M.Case → F.M.Thing → Rival → F.M.Thing → F.M.Time → Prop
  intervenes : F.M.Case → F.M.Thing → Rival → F.M.Thing → F.M.Time → Prop

variable {F} {Rival : Type} (C : SameCaseDesireCompetition F Rival)

-- A positive threshold is a model of one competition, not a
-- numeric interpretation of every desire in the Ethics.
def contestResidual (initial pressure : Nat) (engages : Bool) : Nat :=
  if engages && decide (initial < pressure) then 0 else initial

theorem contestResidualDropsIff (initial pressure : Nat) (engages : Bool)
    (positive : 0 < initial) :
    contestResidual initial pressure engages < initial ↔ engages = true ∧ initial < pressure := by
  cases engages <;> simp [contestResidual,positive]
  by_cases h : initial < pressure <;> simp [h,positive]

/-- A strict reduction of the appraised desire is certified only
when the rival's origin, target, intervention and strength are
jointly placed in the very same case and time. -/
theorem IV15ScopedRivalReduction (U : EvaluativeAimLayer F) (w : F.M.Case)
    (h d p e : F.M.Thing) (q : Rival) (t : F.M.Time)
    (admissible : F.M.isCase w) (desire : U.DesireAt h d e t .avoid)
    (passive : F.layer.affect.Suffers h p) (source : C.bornFrom w h p q t)
    (opposite : C.rivalSeeks w h q e t) (applied : C.intervenes w h q d t)
    (initial pressure : Nat) (positive : 0 < initial) (stronger : initial < pressure) :
    F.M.isCase w ∧ U.DesireAt h d e t .avoid ∧
    F.layer.affect.Suffers h p ∧ C.bornFrom w h p q t ∧
    C.rivalSeeks w h q e t ∧ C.intervenes w h q d t ∧
    contestResidual initial pressure true < initial :=
  ⟨admissible,desire,passive,source,opposite,applied,
    (contestResidualDropsIff initial pressure true positive).mpr ⟨rfl,stronger⟩⟩

/-- "More easily" in the threshold reading of IV.16–17. The
countervailing motive and its intervention are held fixed; the
existential quantifier is over strengths, not over actual rivals. -/
theorem sameRivalLowerThreshold (weak strong : Nat)
    (positive : 0 < weak) (order : weak < strong) :
    (∀ pressure : Nat, contestResidual strong pressure true < strong →
      contestResidual weak pressure true < weak) ∧
    (∃ pressure : Nat, contestResidual weak pressure true < weak ∧
      ¬ contestResidual strong pressure true < strong) := by
  have strongPos := Nat.lt_trans positive order
  constructor
  · intro pressure checks
    have above := ((contestResidualDropsIff strong pressure true strongPos).mp checks).2
    exact (contestResidualDropsIff weak pressure true positive).mpr ⟨rfl,Nat.lt_trans order above⟩
  · refine ⟨strong,(contestResidualDropsIff weak strong true positive).mpr ⟨rfl,order⟩,?_⟩
    exact fun impossible =>
      (Nat.lt_irrefl strong) ((contestResidualDropsIff strong strong true strongPos).mp impossible).2

end EthicaClosed.ThroughIIIAgency

#print axioms EthicaClosed.ThroughIIIAgency.contestResidualDropsIff
#print axioms EthicaClosed.ThroughIIIAgency.IV15ScopedRivalReduction

#print axioms EthicaClosed.ThroughIIIAgency.sameRivalLowerThreshold
