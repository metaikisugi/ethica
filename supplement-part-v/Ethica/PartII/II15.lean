import Ethica.PartII.II14

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M} {V : BodyMotion N}
variable (Q : HumanBodyVocabulary V)

structure IdeaCompositionBridges : Type where
  ideaProperPartOf : M.Idea → M.Idea → Prop
  b15RootRepresentsGodExistence :
    ∀ g root, M.God g → N.comprehensiveIdeaOf root g → M.ideatum root = .existence g
  b15PartsHaveDurationalAndEssentialWitnesses :
    ∀ g b p, M.God g → N.Body b → Q.bodyPartOf p b →
      p ≠ b ∧ M.Exists p ∧ (∃ l r, N.Duration p l r) ∧
      (∃ a, M.AttributeOf a g ∧ N.formalEssenceInAttribute p a) ∧
      (∃ e i, M.ideatum e = .essence p ∧ M.ideatum i = .existence p)
  b15PartExertsConstitutiveCause :
    ∀ b p, N.Body b → Q.bodyPartOf p b → M.Exists p → M.causes p (.existence b)
  b15ContainmentAndConstitutiveOrderAreMereological :
    ∀ b p root e i j, Q.bodyPartOf p b → p ≠ b →
      M.ideatum e = .essence p → M.ideatum i = .existence p → M.ideatum j = .existence b →
      N.objectiveIncludedIn e root → N.ideaRepresentsTemporalExistence e p →
      N.ideaConnection i j → ideaProperPartOf i j

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II15 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (K : ContainmentBridges T.val.val) (W : BodyMotion T.val.val) (U : HumanBodyVocabulary W)
    (L : SixBodyPostulates U) (C : IdeaCompositionBridges U)
    (h g : S.val.val.Thing) (hh : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b j, T.val.val.Body b ∧ T.val.val.primaryIdeaFor j h ∧
      S.val.val.ideatum j = .existence b ∧
      AtLeast S.val.val.Idea U.minDiversity (C.ideaProperPartOf · j) := by
  obtain ⟨b,_,j,body,_,_,primary,rj,bd,_⟩ := II13 S T H B P F O D h g hh actual hg
  obtain ⟨root,comprehensive,_,_⟩ := II03 S T g hg
  have rg := C.b15RootRepresentsGodExistence g root hg comprehensive
  obtain ⟨parts, members, unique⟩ := (L.post1NestedDiverseParts h b hh bd body).1
  have build (a : Fin U.minDiversity) :
      ∃ i, S.val.val.ideatum i = .existence (parts a) ∧ C.ideaProperPartOf i j := by
    have part := (members a).1
    obtain ⟨ne,exist,dur,contained,e,i,re,ri⟩ :=
      C.b15PartsHaveDurationalAndEssentialWitnesses g b (parts a) hg body part
    obtain ⟨inRoot,temporal⟩ :=
      II08cConditional S T K g (parts a) root e hg comprehensive rg re contained
    have ordered := (II07 S T (parts a) b i j ri rj).mp
      (C.b15PartExertsConstitutiveCause b (parts a) body part exist)
    exact ⟨i,ri,C.b15ContainmentAndConstitutiveOrderAreMereological b (parts a) root e i j
      part ne re ri rj inRoot (temporal exist dur) ordered⟩
  classical
  let ideas (a : Fin U.minDiversity) := Classical.choose (build a)
  have matching a := (Classical.choose_spec (build a)).1
  refine ⟨b,j,body,primary,rj,ideas,fun a => (Classical.choose_spec (build a)).2,?_⟩
  intro a c eq
  apply unique
  apply EthicaTarget.existence.inj
  exact (matching a).symm.trans ((congrArg S.val.val.ideatum eq).trans (matching c))

end Extended

/-- Directed order on two tokens can hold without one being a proper
    part of the other. This abstracts the last transition only. -/
theorem ideaOrderIsNotComposition :
    ∃ order part : Bool → Bool → Prop, order false true ∧ ¬ part false true :=
  ⟨fun i j => i = false ∧ j = true,fun _ _ => False,⟨rfl,rfl⟩,id⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II15
#print axioms EthicaPartII.ideaOrderIsNotComposition
