import Ethica.Closed.PartII
import Ethica.PartII.II09

namespace EthicaClosed.ThroughII
open EthicaPartII

variable (F : ThroughII)
abbrev M := F.I.val.val
abbrev N := F.II.val.val

/-- The general attribute case is stated before its application to
ideas. Represented content is not among the explanatory roles of
formal modes in the registered attribute-mediation reading. -/
theorem formalModeCannotBeExplainedQuaRepresentation (d x : F.M.Thing)
    (mode : F.M.Mode x) (t : EthicaTarget F.M.Thing F.M.Operation) :
    ¬ F.explanation.explains d (.asRepresented t) x := by
  intro h
  obtain ⟨_,impossible,_⟩ := F.explanation.mediated d _ x mode h
  cases impossible

theorem II05 (g : F.M.Thing) (i : F.M.Idea)
    (hg : F.M.God g) (actual : F.M.Exists (F.N.ideaMode i)) :
    ∃ a, F.M.thoughtAttribute a ∧
      F.explanation.explains g (.asAttribute a) (F.N.ideaMode i) ∧
      (∀ r, F.explanation.explains g r (F.N.ideaMode i) → r = .asAttribute a) ∧
      (∀ d, ¬ F.explanation.explains d (.asRepresented (F.M.ideatum i)) (F.N.ideaMode i)) := by
  obtain ⟨mode,_⟩ := F.II.property.b05ActualFormalIdeaIsAParticularThought i actual
  obtain ⟨a,thought,formal,only⟩ := EthicaPartII.Extended.II05 F.I F.II g i hg actual
  refine ⟨a,thought,F.explanation.realize g a _ mode formal,?_,?_⟩
  · intro r h
    obtain ⟨b,hr,hb⟩ := F.explanation.mediated g r _ mode h
    have same : b = a := Classical.byContradiction fun ne => only b ne hb
    exact same ▸ hr
  · intro d
    exact F.formalModeCannotBeExplainedQuaRepresentation d _ mode (F.M.ideatum i)

/-- Specialization of the first printed II.5 proof route to the very
same comprehensive idea of II.3, not an arbitrary idea token.
The general theorem above is the formal-mode route. -/
theorem II05Comprehensive (g : F.M.Thing) (hg : F.M.God g) :
    ∃ i a, F.N.comprehensiveIdeaOf i g ∧ F.M.thoughtAttribute a ∧
      F.explanation.explains g (.asAttribute a) (F.N.ideaMode i) ∧
      ¬ F.explanation.explains g (.asRepresented (F.M.ideatum i)) (F.N.ideaMode i) := by
  obtain ⟨i,full,nec,_⟩ := F.II03 g hg
  obtain ⟨a,ta,attr,_,only⟩ := F.II05 g i hg
    (nec F.M.actualCase F.I.property.b13ActualCaseAdmissible)
  exact ⟨i,a,full,ta,attr,only g⟩

/-- The distinction does not erase II.9's proximate formally causal
predecessors: actual idea states still have the whole predecessor
chain, alongside the divine explanation qua thought. -/
theorem II09WithFormalRole (B : FiniteIdeaBridges F.N)
    (g : F.M.Thing) (hg : F.M.God g)
    (w : F.M.Case) (hw : F.M.isCase w) (z : OperativeIdeaState F.N w) :
    (∃ a, F.M.thoughtAttribute a ∧
      F.explanation.explains g (.asAttribute a) (F.N.ideaMode z.val.1)) ∧
    (∃ seq : Nat → OperativeIdeaState F.N w,
      seq 0 = z ∧ ∀ k, FormalIdeaPredecessor F.N w (seq (k+1)) (seq k)) := by
  have finite := B.b09ActualSingularIdeaHasFiniteFormalMode z.val.1 z.property.1
  obtain ⟨a,ta,explanationOfMode,_,_⟩ := F.II05 g z.val.1 hg finite.1
  exact ⟨⟨a,ta,explanationOfMode⟩,EthicaPartII.Extended.II09FormalModeChain F.I F.II B w hw z⟩

end EthicaClosed.ThroughII
#print axioms EthicaClosed.ThroughII.II05
#print axioms EthicaClosed.ThroughII.II05Comprehensive
#print axioms EthicaClosed.ThroughII.II09WithFormalRole

namespace EthicaClosed
open EthicaPartII

/-- Exact projection of the two II.4 content premises. Neither
the record nor its theorems need the token identity premise. -/
structure ComprehensiveContentLaws (S : EthicaPartI.ExtendedModel)
    (N : Vocabulary S.val.val) : Prop where
  inActualIntellect :
    ∀ g i, N.comprehensiveIdeaOf i g → ∃ m, S.val.val.actualIntellect m ∧ S.val.val.ideaInIntellect i m
  fixedScope :
    ∀ g i a, S.val.val.God g → N.comprehensiveIdeaOf i g → S.val.val.AttributeOf a g →
      S.val.val.ideaUnderAttribute i a →
      (S.val.val.TargetBearer (S.val.val.ideatum i) = g ∨
        S.val.val.isAffectionOf (S.val.val.TargetBearer (S.val.val.ideatum i)) g ∧
        S.val.val.ofAttribute (S.val.val.TargetBearer (S.val.val.ideatum i)) a) →
      ∀ y, N.comprehensiveContent i y ↔
        (y = g ∨ S.val.val.inIntellectScope y ∧ S.val.val.followsFromNature g y)

namespace ComprehensiveContentLaws
variable {S : EthicaPartI.ExtendedModel} {N : Vocabulary S.val.val}
    (L : ComprehensiveContentLaws S N)
include L

theorem fixedContent (g : S.val.val.Thing) (hg : S.val.val.God g) (r : S.val.val.Idea)
    (hr : N.comprehensiveIdeaOf r g) :
    ∀ y, N.comprehensiveContent r y ↔
      (y = g ∨ S.val.val.inIntellectScope y ∧ S.val.val.followsFromNature g y) := by
  obtain ⟨k,hk,scope⟩ := EthicaPartI.Extended.I30 S
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 S
  have actual (d : S.val.val.Thing) (hd : S.val.val.God d) : S.val.val.Exists d :=
    EthicaPartI.Extended.I11GivenCandidate S d hd S.val.val.actualCase S.property.b13ActualCaseAdmissible
  have kg := (unique k (actual k hk) hk.1).trans (unique g (actual g hg) hg.1).symm
  obtain ⟨m,im,inside⟩ := L.inActualIntellect g r hr
  obtain ⟨a,ka,ia,object⟩ := scope m r im inside
  exact L.fixedScope g r a hg hr (kg ▸ ka) ia (kg ▸ object)

/-- Only the existence consequence of the cited II.3 is inherited.
No whole-Part-II record, token identity, or unique content premise. -/
theorem uniqueContent (g : S.val.val.Thing) (hg : S.val.val.God g)
    (existsIdea : ∃ i, N.comprehensiveIdeaOf i g) :
    ∃ P : S.val.val.Thing → Prop,
      (∃ i, N.comprehensiveIdeaOf i g ∧ N.comprehensiveContent i = P) ∧
      ∀ j, N.comprehensiveIdeaOf j g → N.comprehensiveContent j = P := by
  obtain ⟨i,hi⟩ := existsIdea
  refine ⟨fun y => y = g ∨ S.val.val.inIntellectScope y ∧ S.val.val.followsFromNature g y,
    ⟨i,hi,funext (fun y => propext (L.fixedContent g hg i hi y))⟩,?_⟩
  exact fun j hj => funext (fun y => propext (L.fixedContent g hg j hj y))

end ComprehensiveContentLaws

namespace ThroughII
variable (F : ThroughII)

def comprehensiveContentLaws : ComprehensiveContentLaws F.I F.N :=
  ⟨F.II.property.b04ComprehensiveIdeaInActualIntellect, F.II.property.b04ComprehensiveScopeIsFixed⟩

theorem II04FixedContent (g : F.M.Thing) (hg : F.M.God g) (r : F.M.Idea)
    (hr : F.N.comprehensiveIdeaOf r g) :
    ∀ y, F.N.comprehensiveContent r y ↔
      (y = g ∨ F.M.inIntellectScope y ∧ F.M.followsFromNature g y) :=
  F.comprehensiveContentLaws.fixedContent g hg r hr

theorem II04UniqueContent (g : F.M.Thing) (hg : F.M.God g) :
    ∃ P : F.M.Thing → Prop,
      (∃ i, F.N.comprehensiveIdeaOf i g ∧ F.N.comprehensiveContent i = P) ∧
      ∀ j, F.N.comprehensiveIdeaOf j g → F.N.comprehensiveContent j = P := by
  obtain ⟨i,hi,_,_⟩ := F.II03 g hg
  exact F.comprehensiveContentLaws.uniqueContent g hg ⟨i,hi⟩

/-- Numerical identity needs the additional common-content
identification bridge, separate from content agreement itself. -/
theorem II04 (g : F.M.Thing) (hg : F.M.God g) :
    ∃ i, F.N.comprehensiveIdeaOf i g ∧
      (∀ d, F.M.InGod d (F.N.ideaMode i) ↔ d = g) ∧
      ∀ j, F.N.comprehensiveIdeaOf j g → i = j := by
  obtain ⟨i,hi,_,hereOnly⟩ := F.II03 g hg
  obtain ⟨P,_,all⟩ := F.II04UniqueContent g hg
  refine ⟨i,hi,hereOnly,fun j hj =>
    F.II.property.b04SameComprehensiveContentSeparatesIdeaTokens g i j hg hi hj ?_⟩
  intro y
  rw [all i hi, all j hj]

/-- Distinguish the cause qua attribute from further explanations
qua a represented object, without identifying their referents. -/
theorem II06 (g x : F.M.Thing) (a : F.M.Attribute)
    (hg : F.M.God g) (hx : F.M.Exists x) (mode : F.M.Mode x)
    (ga : F.M.AttributeOf a g) (own : F.M.ofAttribute x a) :
    F.N.formalCauseAsAttribute g a (.existence x) ∧
      (∀ b, b ≠ a → ¬ F.N.formalCauseAsAttribute g b (.existence x)) ∧
      (∀ r, F.explanation.explains g r x → r = .asAttribute a) := by
  obtain ⟨cause,other⟩ := EthicaPartII.Extended.II06 F.I F.II g x a hg hx mode ga own
  refine ⟨cause,other,?_⟩
  intro r reason
  obtain ⟨b,same,via⟩ := F.explanation.mediated g r x mode reason
  have eq : b = a := Classical.byContradiction (fun ne => other b ne via)
  exact eq ▸ same

end ThroughII
end EthicaClosed
#print axioms EthicaClosed.ThroughII.II04
#print axioms EthicaClosed.ThroughII.II06

#print axioms EthicaClosed.ThroughII.II04FixedContent
#print axioms EthicaClosed.ThroughII.II04UniqueContent

#print axioms EthicaClosed.ComprehensiveContentLaws.fixedContent
#print axioms EthicaClosed.ComprehensiveContentLaws.uniqueContent
