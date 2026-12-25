import Ethica.PartII.II19

namespace EthicaPartII
variable {M : EthicaPartI} (N : Vocabulary M)

structure ReflectiveBridges : Type where
  unionOfIdeaAndThing : M.Idea → M.Thing → Prop
  b20ComprehensiveThoughtSuppliesReflectiveCandidate :
    ∀ g a root h j, M.God g → M.AttributeOf a g → M.thoughtAttribute a →
      N.comprehensiveIdeaOf root g → M.Exists (N.ideaMode root) →
      N.human h → N.primaryIdeaFor j h →
      ∃ i o, M.ideatum i = .existence (N.ideaMode j) ∧
        M.Exists (N.ideaMode i) ∧ M.DeterminateIn M.actualCase (N.ideaMode i) o
  b21ActualObjectAndPerceptionSupportFirstUnion :
    ∀ h b j, N.primaryIdeaFor j h → N.directMindObject h b →
      M.ideatum j = .existence b → M.FiniteDeterminate b →
      (∀ o, N.objectOccurrence b o → PerceivesBodilyOperation (N := N) h b o) →
      unionOfIdeaAndThing j b
  b21PreservesSameUnionUnderOneLevelOfReflection :
    ∀ b j i, unionOfIdeaAndThing j b → M.ideatum j = .existence b →
      M.ideatum i = .existence (N.ideaMode j) →
      M.Exists (N.ideaMode i) → unionOfIdeaAndThing i (N.ideaMode j)

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II20ForPrimary (F : FiniteIdeaBridges T.val.val) (R : ReflectiveBridges T.val.val)
    (h g b : S.val.val.Thing) (hum : T.val.val.human h) (hg : S.val.val.God g)
    (j : S.val.val.Idea) (hp : T.val.val.primaryIdeaFor j h)
    (rb : S.val.val.ideatum j = .existence b) (hb : S.val.val.FiniteDeterminate b) :
    ∃ i, S.val.val.ideatum i = .existence (T.val.val.ideaMode j) ∧
      S.val.val.Exists (T.val.val.ideaMode i) ∧
      (∃ a, S.val.val.thoughtAttribute a ∧
        T.val.val.formalCauseAsAttribute g a (.existence (T.val.val.ideaMode i))) ∧
      ∃ p : S.val.val.Idea, S.val.val.causes (T.val.val.ideaMode p) (.existence (T.val.val.ideaMode i)) := by
  obtain ⟨a,ag,at₀,_⟩ := II01 S T g hg
  obtain ⟨root,full,rootActual,_⟩ := II03 S T g hg
  have ac := S.property.b13ActualCaseAdmissible
  obtain ⟨i,o,ri,ai,oper⟩ := R.b20ComprehensiveThoughtSuppliesReflectiveCandidate
    g a root h j hg ag at₀ full (rootActual _ ac) hum hp
  have formalJ := F.b09ActualSingularIdeaHasFiniteFormalMode j ⟨b,rb,hb⟩
  let z : OperativeIdeaState T.val.val S.val.val.actualCase := ⟨(i,o),⟨T.val.val.ideaMode j,ri,formalJ⟩,oper⟩
  obtain ⟨p,_,edge,_⟩ := II09OneStep S T F _ ac z
  obtain ⟨da,th,origin,_⟩ := II05 S T g i hg ai
  exact ⟨i,ri,ai,⟨da,th,origin⟩,p.val.1,edge⟩

theorem II20 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (F : FiniteIdeaBridges T.val.val) (R : ReflectiveBridges T.val.val)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ j i, T.val.val.primaryIdeaFor j h ∧
      S.val.val.ideatum i = .existence (T.val.val.ideaMode j) ∧
      S.val.val.Exists (T.val.val.ideaMode i) ∧
      (∃ a, S.val.val.thoughtAttribute a ∧
        T.val.val.formalCauseAsAttribute g a (.existence (T.val.val.ideaMode i))) ∧
      ∃ p : S.val.val.Idea, S.val.val.causes (T.val.val.ideaMode p) (.existence (T.val.val.ideaMode i)) := by
  obtain ⟨j,b,hp,_,rb,hb⟩ := II11 S T H B h hum actual
  obtain ⟨i,ri,ai,thought,predecessor⟩ :=
    II20ForPrimary S T F R h g b hum hg j hp rb hb
  exact ⟨j,i,hp,ri,ai,thought,predecessor⟩

/-- If both bodies and minds supply the advertised aligned cause edges,
    II.7 carries that alignment to the two idea edges. Existence of an
    alignment is not a consequence of II.7. -/
theorem II20AlignedLocalOrder (p q b m : S.val.val.Thing)
    (i j k l : S.val.val.Idea)
    (ri : S.val.val.ideatum i = .existence p) (rj : S.val.val.ideatum j = .existence b)
    (rk : S.val.val.ideatum k = .existence q) (rl : S.val.val.ideatum l = .existence m)
    (aligned : S.val.val.causes p (.existence b) ↔ S.val.val.causes q (.existence m)) :
    T.val.val.ideaConnection i j ↔ T.val.val.ideaConnection k l :=
  (II07 S T p b i j ri rj).symm.trans (aligned.trans (II07 S T q m k l rk rl))

/-- II.21 for one given reflective idea of the very primary idea
    selected in II.13. We do not identify parallel ideas with each other. -/
theorem II21 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (R : ReflectiveBridges T.val.val)
    (h g : S.val.val.Thing) (hum : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b j, T.val.val.directMindObject h b ∧ T.val.val.primaryIdeaFor j h ∧
      S.val.val.ideatum j = .existence b ∧ R.unionOfIdeaAndThing j b ∧
      (∃ i, S.val.val.ideatum i = .existence (T.val.val.ideaMode j) ∧
        S.val.val.Exists (T.val.val.ideaMode i) ∧
        R.unionOfIdeaAndThing i (T.val.val.ideaMode j)) := by
  obtain ⟨b,_,j,_,hb,_,hp,rj,db,_⟩ := II13 S T H B P F O D h g hum actual hg
  have first := R.b21ActualObjectAndPerceptionSupportFirstUnion h b j hp db rj hb
    (fun o ho => II12ForPrimary S T H B P F O h g b hum actual hg j hp rj hb o ho)
  obtain ⟨i,ri,ai,_,_⟩ := II20ForPrimary S T F R h g b hum hg j hp rj hb
  exact ⟨b,j,db,hp,rj,first,i,ri,ai,R.b21PreservesSameUnionUnderOneLevelOfReflection b j i first rj ri ai⟩

end Extended

/-- A shared relation of first- and second-order union does not imply
    that first- and second-order idea tokens are numerically identical. -/
theorem sameUnionPatternDoesNotForceSameToken :
    ∃ united : Bool → Nat → Prop, united false 0 ∧ united true 1 ∧ (false : Bool) ≠ true :=
  ⟨fun i n => (i = false ∧ n = 0) ∨ (i = true ∧ n = 1), .inl ⟨rfl,rfl⟩,
    .inr ⟨rfl,rfl⟩,by decide⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II20
#print axioms EthicaPartII.Extended.II20AlignedLocalOrder
#print axioms EthicaPartII.Extended.II21
