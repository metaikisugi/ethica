import Ethica.PartV.AffectStrength

namespace EthicaOriginalLocal

inductive V07Response where
  | rational | particular
  deriving DecidableEq

/-- Time and numerical intensity are separate from support, representation,
    and the incompatibility of the two effects in the same bearer. -/
def v07Power : V07Response → Nat → Nat
  | .rational, _ => 2
  | .particular, 0 => 3
  | .particular, _ + 1 => 2

def v07Contrary (p q : V07Response) (t : Nat) : Prop := p ≠ q ∧ t = 0
def v07CommonPresent (_ : Nat) : Prop := True
def v07BodilyBlock (_ : Nat) : Prop := True
def v07ParticularPresent (t : Nat) : Prop := ¬ v07BodilyBlock t
def v07ExternalSupport (_ : Nat) : Prop := False

/-- Local temporal content of V.A1, for either order of the actual pair. -/
theorem v07ActualConflictResolves (p q : V07Response) (t : Nat)
    (h : v07Contrary p q t) :
    ∃ u, t < u ∧ (v07Power p t ≠ v07Power p u ∨ v07Power q t ≠ v07Power q u) ∧
      ¬ v07Contrary p q u := by
  rcases h with ⟨neq, rfl⟩
  cases p <;> cases q <;> simp_all [v07Contrary, v07Power]
  all_goals exact ⟨1, by decide, by decide⟩

/-- CNR 8584–8601. Even granting an actual blocked presentation of the
    individual, invariant common content and rational response, strict
    restraint relative to the present-source case, and resolution of
    an initially real unsupported conflict, numerical superiority is
    not forced. This does not deny superiority as direction of change. -/
theorem v07ResolutionNeedNotYieldStrictIntensity :
    (∀ t, v07CommonPresent t ∧ v07BodilyBlock t ∧ ¬ v07ParticularPresent t ∧
      ¬ v07ExternalSupport t) ∧
    (∀ t, v07Power .rational t = 2 ∧ 0 < v07Power .particular t ∧
      v07Power .particular t < 4 ∧ v07Power .particular t < 5) ∧
    v07Contrary .rational .particular 0 ∧
    (∀ t, v07Contrary .rational .particular t →
      ∃ u, t < u ∧ v07Power .particular u < v07Power .particular t ∧
        ¬ v07Contrary .rational .particular u) ∧
    (∀ t, v07Power .rational t ≤ v07Power .particular t) := by
  refine ⟨fun _ => ⟨trivial,trivial,fun h => h trivial,id⟩,?_,⟨by decide,rfl⟩,?_,?_⟩
  · intro t
    cases t <;> simp [v07Power]
  · intro t h
    rcases h with ⟨_, rfl⟩
    exact ⟨1,by decide,by decide,fun h => Nat.noConfusion h.2⟩
  · intro t
    cases t <;> simp [v07Power]

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v07ActualConflictResolves
#print axioms EthicaOriginalLocal.v07ResolutionNeedNotYieldStrictIntensity
