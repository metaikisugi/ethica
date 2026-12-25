import Ethica.Pure.AffectionInformation

namespace EthicaPure.System
universe u
variable (S : System.{u})

/-- An object may be presented under more than one attribute. The
underlying object is shared, but the two explanatory presentations
are different typed roles, not two substances. -/
inductive AttributeRole
  | thought | extension
  deriving DecidableEq

def Carrier (role : AttributeRole) : Type u :=
  match role with
  | .thought => S.I.val.Idea
  | .extension => S.I.val.Thing

abbrev Node := Sigma S.Carrier

def InRoleEdge : (r : AttributeRole) → S.Carrier r → S.Carrier r → Prop
  | .thought, i, j => S.canonicalIdeaEdge i j
  | .extension, b, c => S.I.val.causes b (.existence c)

inductive PresentedCause : S.Node → S.Node → Prop where
  | sameRole (r : AttributeRole) (a b : S.Carrier r) :
      S.InRoleEdge r a b → PresentedCause ⟨r,a⟩ ⟨r,b⟩

theorem ii06PresentedCausePreservesAttributeRole (a b : S.Node)
    (edge : S.PresentedCause a b) : a.1 = b.1 := by
  cases edge
  rfl

/-- III.2 for attribute-typed presentations. II.6's same-role result
is directly used. Token-level causal knowledge and parallel order
are unaffected; this is not a proof that every raw cause is so typed. -/
theorem iii02NoCrossAttributeDetermination
    (i : S.I.val.Idea) (b : S.I.val.Thing) :
    ¬ S.PresentedCause ⟨.extension,b⟩ ⟨.thought,i⟩ ∧
      ¬ S.PresentedCause ⟨.thought,i⟩ ⟨.extension,b⟩ :=
  ⟨fun h => AttributeRole.noConfusion (S.ii06PresentedCausePreservesAttributeRole _ _ h),
    fun h => AttributeRole.noConfusion (S.ii06PresentedCausePreservesAttributeRole _ _ h)⟩

/-- A packet of idea contributions selected for one mind and effect.
The packet is not assumed to be the complete cause of that effect. -/
structure IdeaPacket (h : S.I.val.Thing) (effect : S.I.val.Idea) where
  grounds : List S.I.val.Idea
  nonempty : grounds ≠ []
  held : ∀ i ∈ grounds, S.N.ideaHeldBy i h

def AdequatePacket {h : S.I.val.Thing} {effect : S.I.val.Idea}
    (P : S.IdeaPacket h effect) : Prop :=
  ∀ i ∈ P.grounds, PartII.AdequateIdea S.N i

def HasInadequateGround {h : S.I.val.Thing} {effect : S.I.val.Idea}
    (P : S.IdeaPacket h effect) : Prop :=
  ∃ i ∈ P.grounds, S.MissingIntrinsicMark i

/-- The two-way distinction between adequately and inadequately
explained idea packets, under one fixed subject and effect index.
This does not infer agency merely from possession of an idea. -/
theorem iii01PacketAdequacyDichotomy {h : S.I.val.Thing} {effect : S.I.val.Idea}
    (P : S.IdeaPacket h effect) : S.AdequatePacket P ↔ ¬ S.HasInadequateGround P := by
  constructor
  · intro all
    rintro ⟨i,mem,missing⟩
    exact (S.adequateIffNoMissingIntrinsicMark i).mp (all i mem) missing
  · intro noMissing i mem
    exact (S.adequateIffNoMissingIntrinsicMark i).mpr
      (fun missing => noMissing ⟨i,mem,missing⟩)

/-- III.3 under a stated all-grounds reading of the explanatory basis:
no inadequate ground can be in an adequate packet, and at least
one ground exists. The causal link to D1 agency is not assumed. -/
theorem iii03AllGroundsAdequateOnSpecifiedBasis {h : S.I.val.Thing} {effect : S.I.val.Idea}
    (P : S.IdeaPacket h effect) (completeInThisReading : ¬ S.HasInadequateGround P) :
    (∀ i ∈ P.grounds, PartII.AdequateIdea S.N i) ∧
      ∃ i ∈ P.grounds, PartII.AdequateIdea S.N i := by
  have adequacy := (S.iii01PacketAdequacyDichotomy P).mpr completeInThisReading
  refine ⟨adequacy,?_⟩
  cases eq : P.grounds with
  | nil => exact False.elim (P.nonempty eq)
  | cons a l =>
    have mem : a ∈ P.grounds := eq.symm ▸ List.Mem.head l
    exact ⟨a,List.Mem.head l,adequacy a mem⟩

end EthicaPure.System
