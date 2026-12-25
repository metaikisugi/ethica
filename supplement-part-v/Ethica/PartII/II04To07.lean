import Ethica.PartII.II01To03

namespace EthicaPartII.Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

/-- Universality of content and numerical uniqueness of the vehicle
    of that content are separated. I.14c1 identifies God's bearer, not
    the idea token. Token identity is an explicitly named bridge. -/
theorem II04 (g : S.val.val.Thing) (hg : S.val.val.God g) :
    ∃ i, T.val.val.comprehensiveIdeaOf i g ∧
      ∀ j, T.val.val.comprehensiveIdeaOf j g → i = j := by
  obtain ⟨i,hi,_,_⟩ := II03 S T g hg
  obtain ⟨k,hk,scope⟩ := EthicaPartI.Extended.I30 S
  have actual (d : S.val.val.Thing) (hd : S.val.val.God d) : S.val.val.Exists d :=
    EthicaPartI.Extended.I11GivenCandidate S d hd S.val.val.actualCase S.property.b13ActualCaseAdmissible
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 S
  have kg := (unique k (actual k hk) hk.1).trans (unique g (actual g hg) hg.1).symm
  have normalized (r : S.val.val.Idea) (hr : T.val.val.comprehensiveIdeaOf r g) :
      ∀ y, T.val.val.comprehensiveContent r y ↔
        (y = g ∨ S.val.val.inIntellectScope y ∧ S.val.val.followsFromNature g y) := by
    obtain ⟨m,im,inside⟩ := T.property.b04ComprehensiveIdeaInActualIntellect g r hr
    obtain ⟨a,ah,ia,object⟩ := scope m r im inside
    exact T.property.b04ComprehensiveScopeIsFixed g r a hg hr (kg ▸ ah) ia (kg ▸ object)
  exact ⟨i,hi,fun j hj =>
    T.property.b04SameComprehensiveContentSeparatesIdeaTokens g i j hg hi hj
      (fun x => (normalized i hi x).trans (normalized j hj x).symm)⟩

/-- II.6: the formal existence-cause under one attribute is kept
    separate from causation of its represented object. -/
theorem II06 (g x : S.val.val.Thing) (a : S.val.val.Attribute)
    (hg : S.val.val.God g) (hx : S.val.val.Exists x)
    (mode : S.val.val.Mode x) (ga : S.val.val.AttributeOf a g)
    (own : S.val.val.ofAttribute x a) :
      T.val.val.formalCauseAsAttribute g a (.existence x) ∧
        ∀ b, b ≠ a → ¬ T.val.val.formalCauseAsAttribute g b (.existence x) := by
  have nx : x ≠ g := fun e => EthicaPartI.Extended.ModeCannotBeSubstance S x mode (e.symm ▸ hg.1)
  have caused := EthicaPartI.Extended.I16c1 S g hg x
    (S.property.b18ActualEffectInIntellectScope g x hg hx nx)
  have self := EthicaPartI.Extended.I10 S g a hg.1 ga
  have noOther := T.property.b06SelfConceivedAttributeExcludesOtherAttributeFromMode x a
    (T.property.b06AssignedAttributeCorrespondsToConcept x a own) self
  exact ⟨T.property.b06AttributedModeHasFormalCauseQuaAttribute g a x hg ga own caused,
    fun b diff assumed =>
      noOther b diff (T.property.b06AttributedCauseControlsAttributeOfConcept g b x assumed)⟩

/-- II.5 verified as the formal-mode case of II.6, sharing its local
    auxiliaries. This is not an assertion that the earlier claim used
    II.6 as a printed citation. -/
theorem II05 (g : S.val.val.Thing) (i : S.val.val.Idea)
    (hg : S.val.val.God g) (actual : S.val.val.Exists (T.val.val.ideaMode i)) :
    ∃ a, S.val.val.thoughtAttribute a ∧
      T.val.val.formalCauseAsAttribute g a (.existence (T.val.val.ideaMode i)) ∧
      ∀ b, b ≠ a → ¬ T.val.val.formalCauseAsAttribute g b (.existence (T.val.val.ideaMode i)) := by
  obtain ⟨mode,thought⟩ := T.property.b05ActualFormalIdeaIsAParticularThought i actual
  obtain ⟨a,ga,ta,all⟩ := II01 S T g hg
  exact ⟨a,ta,II06 S T g (T.val.val.ideaMode i) a hg actual mode ga (all _ thought)⟩

/-- II.7's immediate causal link: compare two ideas with their
    actual typed existence-targets. The two directions use separate
    bridges, and neither is construed as a claim of token identity. -/
theorem II07Tagged (c : S.val.val.Thing)
    (t : EthicaTarget S.val.val.Thing S.val.val.Operation) (i j : S.val.val.Idea)
    (ri : S.val.val.ideatum i = .existence c) (rj : S.val.val.ideatum j = t) :
      S.val.val.causes c t ↔ T.val.val.ideaConnection i j := by
  refine ⟨?_, T.property.b07IdeaOrderReflectsCausation c t i j ri rj⟩
  intro h
  exact T.property.b07AlignedKnowledgeYieldsIdeaOrder c t i j ri rj
    ((EthicaPartI.Core.A4 S.val c t h).1)

theorem II07 (c y : S.val.val.Thing) (i j : S.val.val.Idea)
    (ri : S.val.val.ideatum i = .existence c) (rj : S.val.val.ideatum j = .existence y) :
      S.val.val.causes c (.existence y) ↔ T.val.val.ideaConnection i j :=
  II07Tagged S T c (.existence y) i j ri rj

end EthicaPartII.Extended

#print axioms EthicaPartII.Extended.II04
#print axioms EthicaPartII.Extended.II05
#print axioms EthicaPartII.Extended.II07
