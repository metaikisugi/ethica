import Ethica.Closed.PartII
import Ethica.PartII.II04To07

namespace EthicaClosed
open EthicaPartI

namespace ThroughII
variable (F : ThroughII)

def IdeaEdge (x y : F.I.val.val.Thing) : Prop :=
  ∃ i j, F.I.val.val.ideatum i = .existence x ∧
    F.I.val.val.ideatum j = .existence y ∧
    F.II.val.val.ideaConnection i j

/-- II.7 plus the coverage law: every actual bodily/thought causal
edge has representatives in the corresponding idea order, and
every reported edge on those tags reflects the corresponding cause.
The registered existing theorem is called for both directions. -/
theorem II07Actual (x y : F.I.val.val.Thing)
    (actualX : F.I.val.val.Exists x)
    (actualY : F.I.val.val.Exists y) :
    F.I.val.val.causes x (.existence y) ↔ F.IdeaEdge x y := by
  constructor
  · intro causal
    obtain ⟨i,ri⟩ := F.representation.representsActual x actualX
    obtain ⟨j,rj⟩ := F.representation.representsActual y actualY
    exact ⟨i,j,ri,rj,(EthicaPartII.Extended.II07Tagged F.I F.II
      x (.existence y) i j ri rj).mp causal⟩
  · rintro ⟨i,j,ri,rj,intellectual⟩
    exact (EthicaPartII.Extended.II07Tagged F.I F.II
      x (.existence y) i j ri rj).mpr intellectual

inductive Path {A : Type _} (rel : A → A → Prop) : A → A → Prop where
  | edge {x y} : rel x y → Path rel x y
  | cons {x y z} : rel x y → Path rel y z → Path rel x z

/-- Transport entire finite nonempty paths among actual things.
Using the actual-thing subtype ensures every intermediate point
falls under the same declared coverage, not only the endpoints. -/
theorem II07ActualPaths
    (x y : {z : F.I.val.val.Thing // F.I.val.val.Exists z}) :
    Path (fun a b : {z : F.I.val.val.Thing // F.I.val.val.Exists z} =>
      F.I.val.val.causes a.val (.existence b.val)) x y ↔
    Path (fun a b : {z : F.I.val.val.Thing // F.I.val.val.Exists z} =>
      F.IdeaEdge a.val b.val) x y := by
  constructor
  · intro route
    induction route with
    | @edge a b h => exact .edge ((F.II07Actual a.val b.val a.property b.property).mp h)
    | @cons a b c h _ ih =>
      exact .cons ((F.II07Actual a.val b.val a.property b.property).mp h) ih
  · intro route
    induction route with
    | @edge a b h => exact .edge ((F.II07Actual a.val b.val a.property b.property).mpr h)
    | @cons a b c h _ ih =>
      exact .cons ((F.II07Actual a.val b.val a.property b.property).mpr h) ih

end ThroughII
end EthicaClosed
#print axioms EthicaClosed.ThroughII.II07Actual
#print axioms EthicaClosed.ThroughII.II07ActualPaths
