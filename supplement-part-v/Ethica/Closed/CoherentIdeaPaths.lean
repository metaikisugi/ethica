import Ethica.Closed.ParallelRepresentation
import Ethica.PartII.II09

namespace EthicaClosed.ThroughII
open EthicaPartI

variable (F : ThroughII)
abbrev ActualObject := { x : F.I.val.val.Thing // F.I.val.val.Exists x }

/-- The idea token at each vertex is fixed before lifting any edge. -/
abbrev ExistenceTagSection :=
  ∀ x : F.ActualObject, { i : F.I.val.val.Idea // F.I.val.val.ideatum i = .existence x.val }

noncomputable def existenceTagSection : F.ExistenceTagSection :=
  fun x => ⟨Classical.choose (F.representation.representsActual x.val x.property),
    Classical.choose_spec (F.representation.representsActual x.val x.property)⟩

/-- A lift to a path of idea tokens, not just a path of object
    pairs with a potentially different witness for every edge. -/
theorem II07LiftAlongTagSection (rep : F.ExistenceTagSection)
    (x y : F.ActualObject) :
    Path (fun a b : F.ActualObject => F.I.val.val.causes a.val (.existence b.val)) x y →
    Path F.II.val.val.ideaConnection (rep x).val (rep y).val := by
  have lift (a b : F.ActualObject) (edge : F.I.val.val.causes a.val (.existence b.val)) :
      F.II.val.val.ideaConnection (rep a).val (rep b).val :=
    (EthicaPartII.Extended.II07Tagged F.I F.II a.val (.existence b.val)
      (rep a).val (rep b).val (rep a).property (rep b).property).mp edge
  intro route
  induction route with
  | @edge a b h => exact .edge (lift a b h)
  | @cons a b c h _ tail => exact .cons (lift a b h) tail

/-- A converse has to carry an actual existence ideatum at every
    intermediate idea, not only at the endpoints. -/
structure ActualExistenceIdea where
  object : F.ActualObject
  token : F.I.val.val.Idea
  tag : F.I.val.val.ideatum token = .existence object.val

theorem II07ProjectTypedIdeaPath (i j : F.ActualExistenceIdea) :
    Path (fun a b : F.ActualExistenceIdea => F.II.val.val.ideaConnection a.token b.token) i j →
    Path (fun a b : F.ActualObject => F.I.val.val.causes a.val (.existence b.val)) i.object j.object := by
  have lower (a b : F.ActualExistenceIdea) (edge : F.II.val.val.ideaConnection a.token b.token) :
      F.I.val.val.causes a.object.val (.existence b.object.val) :=
    (EthicaPartII.Extended.II07Tagged F.I F.II a.object.val (.existence b.object.val)
      a.token b.token a.tag b.tag).mpr edge
  intro route
  induction route with
  | @edge a b h => exact .edge (lower a b h)
  | @cons a b c h _ tail => exact .cons (lower a b h) tail

end ThroughII
end EthicaClosed

namespace EthicaClosed.ThroughII
open EthicaPartI EthicaPartII
variable (F : ThroughII)

/-- Retain the operative state together with the actual existence
    target. The existence tag is not a claim of a target causal edge. -/
structure TaggedOperativeIdea (w : F.I.val.val.Case) where
  state : OperativeIdeaState F.II.val.val w
  target : F.ActualObject
  tag : F.I.val.val.ideatum state.val.1 = .existence target.val

/-- II.9 steps transport only on the domain where the displayed steps
    also obey the II.7 connection. Both roles of the intermediates
    are kept throughout the recursion. -/
theorem II09ProjectAlignedFormalPath (w : F.I.val.val.Case)
    (a b : F.TaggedOperativeIdea w) :
    Path (fun p q : F.TaggedOperativeIdea w =>
      FormalIdeaPredecessor F.II.val.val w p.state q.state ∧
      F.II.val.val.ideaConnection p.state.val.1 q.state.val.1) a b →
    Path (fun x y : F.ActualObject => F.I.val.val.causes x.val (.existence y.val)) a.target b.target := by
  have project (p q : F.TaggedOperativeIdea w)
      (eq : F.II.val.val.ideaConnection p.state.val.1 q.state.val.1) :
      F.I.val.val.causes p.target.val (.existence q.target.val) :=
    (EthicaPartII.Extended.II07Tagged F.I F.II p.target.val (.existence q.target.val)
      p.state.val.1 q.state.val.1 p.tag q.tag).mpr eq
  intro path
  induction path with
  | @edge p q h => exact .edge (project p q h.2)
  | @cons p q r h _ rest => exact .cons (project p q h.2) rest

end EthicaClosed.ThroughII
