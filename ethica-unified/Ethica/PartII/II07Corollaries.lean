import Ethica.PartII.II04To07
import Ethica.PartII.InitialModel

namespace EthicaPartII

variable {M : EthicaPartI} (N : Vocabulary M)

/-- Fixed content is not the same claim as unique physical/logical
    realization of that content. -/
theorem qualifiedII04BridgeIffUniqueIdea (g : M.Thing)
    (someIdea : ∃ i, N.comprehensiveIdeaOf i g)
    (uniform : ∀ i j, N.comprehensiveIdeaOf i g → N.comprehensiveIdeaOf j g →
      ∀ y, N.comprehensiveContent i y ↔ N.comprehensiveContent j y) :
    (∀ i j, N.comprehensiveIdeaOf i g → N.comprehensiveIdeaOf j g →
      (∀ y, N.comprehensiveContent i y ↔ N.comprehensiveContent j y) → i = j) ↔
    (∃ i, N.comprehensiveIdeaOf i g ∧ ∀ j, N.comprehensiveIdeaOf j g → i = j) := by
  constructor
  · intro separation
    obtain ⟨i,hi⟩ := someIdea
    exact ⟨i,hi,fun j hj => separation i j hi hj (uniform i j hi hj)⟩
  · rintro ⟨root,_,only⟩ i j hi hj _
    exact (only i hi).symm.trans (only j hj)

def HasIdeaOfExistence (x : M.Thing) : Prop :=
  ∃ i, M.ideatum i = .existence x

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

/-- II.5's earlier route provides the comprehensive exemplar by
    actually calling II.3. The extension to a general idea is the
    formal-mode route II.05, not an unlicensed extrapolation. -/
theorem II05FirstExample (g : S.val.val.Thing) (hg : S.val.val.God g) :
    ∃ i a, T.val.val.comprehensiveIdeaOf i g ∧ S.val.val.thoughtAttribute a ∧
      T.val.val.formalCauseAsAttribute g a (.existence (T.val.val.ideaMode i)) := by
  obtain ⟨i,hi,nec,_⟩ := II03 S T g hg
  obtain ⟨a,ta,formal,_⟩ := II05 S T g i hg
    (nec S.val.val.actualCase S.property.b13ActualCaseAdmissible)
  exact ⟨i,a,hi,ta,formal⟩

/-- II.6c's negative half. A non-thinking mode under its own non-
    thought attribute is not formally caused by God qua thinking.
    This does not say God is not its cause absolutely speaking. -/
theorem II06c (g x : S.val.val.Thing) (a : S.val.val.Attribute)
    (hg : S.val.val.God g) (hx : S.val.val.Exists x) (mode : S.val.val.Mode x)
    (attr : S.val.val.AttributeOf a g) (own : S.val.val.ofAttribute x a)
    (notThinking : ¬ S.val.val.thoughtAttribute a) :
    ∀ b, S.val.val.thoughtAttribute b → ¬ T.val.val.formalCauseAsAttribute g b (.existence x) := by
  intro b thinking
  apply (II06 S T g x a hg hx mode attr own).2 b
  exact fun eq => notThinking (eq ▸ thinking)

/-- II.7c as the equivalence of particular causal edges and
    objectively represented edges, conditional on the representation
    of both endpoints. Representation coverage is not derived from A4. -/
theorem II07cCoverage (g x : S.val.val.Thing)
    (hgIdea : HasIdeaOfExistence g) (hxIdea : HasIdeaOfExistence x) :
    S.val.val.causes g (.existence x) ↔
      ∃ i j, S.val.val.ideatum i = .existence g ∧
        S.val.val.ideatum j = .existence x ∧ T.val.val.ideaConnection i j := by
  constructor
  · intro c
    obtain ⟨i,ri⟩ := hgIdea
    obtain ⟨j,rj⟩ := hxIdea
    exact ⟨i,j,ri,rj,(II07 S T g x i j ri rj).mp c⟩
  · rintro ⟨i,j,ri,rj,h⟩
    exact (II07 S T g x i j ri rj).mpr h

end Extended

namespace Audit
open EthicaPartI.Audit

def trueCausationNoIdeaConnection : Vocabulary finiteAndInfinite :=
  { firstII with ideaConnection _ _ := False }

theorem noIdeaConnectionCore : trueCausationNoIdeaConnection.CoreLaws := by
  have h := firstIICore
  exact ⟨h.d2,h.d3,h.d5,h.d6,h.a1,h.a2,h.a3,h.a4,h.a5⟩

/-- I.1--I.36 with the existing bridges, and the Part II Core,
    are compatible with absence of idea-connection even under A4. -/
theorem ii07A4WithoutTransportIsInsufficient :
    ∃ N : CoreModel mixedExtended, ∃ i c y,
      mixedExtended.val.val.ideatum i = .existence c ∧
      mixedExtended.val.val.ideatum i = .existence y ∧
      mixedExtended.val.val.causes c (.existence y) ∧
      mixedExtended.val.val.dependsForKnowledge (.existence y) c ∧
        ¬ N.val.ideaConnection i i :=
  ⟨⟨trueCausationNoIdeaConnection,noIdeaConnectionCore⟩,(),(0 : Nat),(0 : Nat),
     rfl,rfl,.inl rfl,.inl rfl,id⟩

theorem mixedII04AndII07 :
    (∃ i, firstII.comprehensiveIdeaOf i (0 : Nat) ∧
      ∀ j, firstII.comprehensiveIdeaOf j (0 : Nat) → i = j) ∧
    firstII.ideaConnection () () :=
  ⟨Extended.II04 mixedExtended firstIIExtended (0 : Nat) mixedGod,
    (Extended.II07 mixedExtended firstIIExtended (0 : Nat) (0 : Nat) () () rfl rfl).mp (.inl rfl)⟩

end Audit
end EthicaPartII

#print axioms EthicaPartII.qualifiedII04BridgeIffUniqueIdea
#print axioms EthicaPartII.Audit.ii07A4WithoutTransportIsInsufficient
