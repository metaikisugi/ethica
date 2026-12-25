import Ethica.PartV.AffectStrength

namespace EthicaOriginalLocal

inductive LocalV05Presentation where
  | plain | free | necessary | possible | contingent
  deriving DecidableEq

open LocalV05Presentation

/-- The base affect magnitude and other circumstances are held fixed.
Only the share attributed to the represented object differs. -/
def localV05Share : LocalV05Presentation → Nat
  | plain => 2
  | free => 5
  | necessary => 3
  | possible | contingent => 1

def localV05Strength (x : LocalV05Presentation) : Nat :=
  EthicaPartIII.WeightedAttribution 2 (localV05Share x)

def localV05AwareOfAct (x : LocalV05Presentation) : Prop := x = plain ∨ x = free
def localV05KnowsCauses (x : LocalV05Presentation) : Prop := x = necessary
def localV05ImaginesFree (x : LocalV05Presentation) : Prop := x = free

/-- CNR 8540–8549. III.49 and IV.11's comparisons are exercised
with a fixed positive base magnitude. The II.35 scholium's weak
diagnosis of the illusion holds: imagining freedom accompanies
awareness and ignorance of causes. The reverse is not forced. -/
theorem v05IgnoranceOfCausesDoesNotForceFreePresentation :
    localV05Strength necessary < localV05Strength free ∧
    localV05Strength possible < localV05Strength necessary ∧
    localV05Strength contingent < localV05Strength necessary ∧
    (∀ p, localV05ImaginesFree p → localV05AwareOfAct p ∧ ¬ localV05KnowsCauses p) ∧
    localV05AwareOfAct plain ∧ ¬ localV05KnowsCauses plain ∧ ¬ localV05ImaginesFree plain ∧
    localV05Strength plain < localV05Strength necessary := by
  have positive : (0 : Nat) < 2 := by decide
  refine ⟨EthicaPartIII.III49 2 5 3 positive (by decide),by decide,by decide,?_,
    .inl rfl,?_,?_,by decide⟩
  · intro p h
    change p = free at h
    subst p
    exact ⟨.inr rfl,fun eq => by cases eq⟩
  · intro h; cases h
  · intro h; cases h

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v05IgnoranceOfCausesDoesNotForceFreePresentation
