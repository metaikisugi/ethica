import Ethica.PartII.BodyPostulates

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M} {V : BodyMotion N}
variable (Q : HumanBodyVocabulary V)

def AffectedInput (b : M.Thing) (o : M.Operation) : Prop :=
  ∃ e, N.Body e ∧ e ≠ b ∧ Q.externallyAffects e b o

def AffectingOutput (b : M.Thing) (o : M.Operation) : Prop :=
  ∃ e, N.Body e ∧ e ≠ b ∧ Q.disposesExternal b e o

def PerceivesBodilyOperation (h b : M.Thing) (o : M.Operation) : Prop :=
  ∃ i, N.occurrenceRepresentedBy i b o ∧ N.perceivesOccurrenceIdea h i

/-- II.14 concerns the body that is the direct object of this human's mind.
    Do not impose II.12's perception bridge on every bodily part. -/
structure PerceptionBridges : Prop where
  b14AffectedInputIsOccurrence :
    ∀ h b o, N.human h → N.directMindObject h b → AffectedInput Q b o → N.objectOccurrence b o
  b14AffectingDispositionIsOccurrence :
    ∀ h b o, N.human h → N.directMindObject h b → AffectingOutput Q b o → N.objectOccurrence b o

/-- This stronger, finite numerical reading is not implied by
    qualitative coverage. One percept may represent more than one
    operation unless a separation condition is imposed. -/
def IndividualPerceptsSeparateOperations (h b : M.Thing) : Prop :=
  ∀ i o p, N.perceivesOccurrenceIdea h i →
    N.occurrenceRepresentedBy i b o → N.occurrenceRepresentedBy i b p → o = p

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)
variable (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
variable (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
variable (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
include H B P F O D

theorem II14 (W : BodyMotion T.val.val) (U : HumanBodyVocabulary W)
    (L : SixBodyPostulates U) (K : PerceptionBridges U)
    (h g : S.val.val.Thing) (hh : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b, T.val.val.Body b ∧ T.val.val.directMindObject h b ∧
      (∀ o, AffectedInput U b o ∨ AffectingOutput U b o → PerceivesBodilyOperation (N := T.val.val) h b o) ∧
      AtLeast S.val.val.Operation U.minDiversity
        (fun o => AffectedInput U b o ∧ PerceivesBodilyOperation (N := T.val.val) h b o) ∧
      AtLeast S.val.val.Operation U.minDiversity
        (fun o => AffectingOutput U b o ∧ PerceivesBodilyOperation (N := T.val.val) h b o) := by
  obtain ⟨b,_,j,body,fin,_,primary,rj,bd,_⟩ := II13 S T H B P F O D h g hh actual hg
  have cover (o) (ho : AffectedInput U b o ∨ AffectingOutput U b o) :
      PerceivesBodilyOperation (N := T.val.val) h b o :=
    II12ForPrimary S T H B P F O h g b hh actual hg j primary rj fin o
      (ho.elim (K.b14AffectedInputIsOccurrence h b o hh bd) (K.b14AffectingDispositionIsOccurrence h b o hh bd))
  obtain ⟨p, hp, pInj⟩ := L.post3ExternalReceptivityOfPartsAndWhole h b hh bd body b (.inl rfl)
  obtain ⟨q, hq, qInj⟩ := (L.post6ExternalActivity h b hh bd body).2
  exact ⟨b,body,bd,cover,⟨p,fun i => ⟨hp i, cover _ (.inl (hp i))⟩,pInj⟩,
    ⟨q,fun i => ⟨hq i,cover _ (.inr (hq i))⟩,qInj⟩⟩

end Extended

/-- Any k distinct covered operations give at least k distinct percept
    tokens only under separation; no arithmetic addition of overlapping
    sets of incoming and outgoing operations is asserted. -/
theorem perceptionCardinalityRequiresSeparation (h b : M.Thing) (k : Nat)
    (sep : IndividualPerceptsSeparateOperations (N := N) h b)
    (operations : AtLeast M.Operation k (PerceivesBodilyOperation (N := N) h b)) :
    AtLeast M.Idea k (fun i => N.perceivesOccurrenceIdea h i) := by
  classical
  obtain ⟨op,hop,inj⟩ := operations
  let i (a : Fin k) := Classical.choose (hop a)
  have spec (a : Fin k) := Classical.choose_spec (hop a)
  refine ⟨i,fun a => (spec a).2,?_⟩
  intro a c eq
  exact inj a c (sep (i a) (op a) (op c) (spec a).2 (spec a).1 (eq.symm ▸ (spec c).1))

/-- A coverage relation need not be injective, even for just two
    operations. This audits the finite counting inference, not II.14
    read as a qualitative claim about what can be perceived. -/
theorem coverageByOnePerceptDoesNotGiveTwo :
    (∀ _ : Bool, ∃ _ : Unit, True) ∧ ¬ AtLeast Unit 2 (fun _ => True) := by
  refine ⟨fun _ => ⟨(),trivial⟩,?_⟩
  rintro ⟨f,_,inj⟩
  have eq : (0 : Fin 2) = 1 := inj 0 1 (Subsingleton.elim (f 0) (f 1))
  exact (by decide : (0 : Fin 2) ≠ 1) eq

end EthicaPartII
#print axioms EthicaPartII.Extended.II14
#print axioms EthicaPartII.perceptionCardinalityRequiresSeparation
#print axioms EthicaPartII.coverageByOnePerceptDoesNotGiveTwo
