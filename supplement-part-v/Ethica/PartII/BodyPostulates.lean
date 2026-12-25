import Ethica.PartII.BodyPersistence

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M}

/-- Quantitative diversity logs a chosen finite lower bound. It
    neither fixes the total number of states nor interprets "many"
    as precisely two. -/
def AtLeast (A : Type) (k : Nat) (p : A → Prop) : Prop :=
  ∃ f : Fin k → A, (∀ i, p (f i)) ∧ ∀ i j, f i = f j → i = j

structure HumanBodyVocabulary (V : BodyMotion N) where
  minDiversity : Nat
  bodyPartOf : M.Thing → M.Thing → Prop
  intricatelyComposite : M.Thing → Prop
  partKind : M.Thing → Nat
  fluidPart : M.Thing → Prop
  softPart : M.Thing → Prop
  hardPart : M.Thing → Prop
  externallyAffects : M.Thing → M.Thing → M.Operation → Prop
  disposesExternal : M.Thing → M.Thing → M.Operation → Prop
  movesExternal : M.Thing → M.Thing → M.Operation → Prop
  continuouslyDependsForRenewal : M.Thing → M.Thing → Prop
  repeatedlyDrivesPartInto : M.Thing → M.Thing → M.Thing → Prop
  surfaceChangesOnRepeatedImpact : M.Thing → M.Thing → M.Thing → Prop
  impressesTraceOf : M.Thing → M.Thing → M.Thing → Prop

variable {V : BodyMotion N} (Q : HumanBodyVocabulary V)

/-- Each printed postulate is a separate proposition. An actual
    agent/body relation is required; these are not laws for all bodies. -/
structure SixBodyPostulates : Prop where
  nontrivialDiversity : 2 ≤ Q.minDiversity
  post1NestedDiverseParts :
    ∀ h b, N.human h → N.directMindObject h b → N.Body b →
      (AtLeast M.Thing Q.minDiversity (fun p => Q.bodyPartOf p b ∧ Q.intricatelyComposite p)) ∧
      (∃ p q, Q.bodyPartOf p b ∧ Q.bodyPartOf q b ∧ Q.partKind p ≠ Q.partKind q)
  post2ThreeMaterialRoles :
    ∀ h b, N.human h → N.directMindObject h b → N.Body b →
      (∃ f, Q.bodyPartOf f b ∧ Q.fluidPart f) ∧
      (∃ s, Q.bodyPartOf s b ∧ Q.softPart s) ∧
      ∃ k, Q.bodyPartOf k b ∧ Q.hardPart k
  post3ExternalReceptivityOfPartsAndWhole :
    ∀ h b, N.human h → N.directMindObject h b → N.Body b →
      ∀ z, z = b ∨ Q.bodyPartOf z b →
        AtLeast M.Operation Q.minDiversity (fun o => ∃ e, N.Body e ∧ e ≠ b ∧ Q.externallyAffects e z o)
  post4NeedsManyRenewingBodies :
    ∀ h b, N.human h → N.directMindObject h b → N.Body b →
      AtLeast M.Thing Q.minDiversity
        (fun e => N.Body e ∧ e ≠ b ∧ Q.continuouslyDependsForRenewal b e)
  post5RepeatedImpactChangesSurfaceAndImpressesTrace :
    ∀ h b p q e, N.human h → N.directMindObject h b → N.Body b →
      Q.bodyPartOf p b → Q.bodyPartOf q b → Q.fluidPart p → Q.softPart q →
      N.Body e → e ≠ b → Q.repeatedlyDrivesPartInto e p q →
      Q.surfaceChangesOnRepeatedImpact e p q ∧ Q.impressesTraceOf q p e
  post6ExternalActivity :
    ∀ h b, N.human h → N.directMindObject h b → N.Body b →
      (AtLeast M.Operation Q.minDiversity (fun o => ∃ e, N.Body e ∧ e ≠ b ∧ Q.movesExternal b e o)) ∧
      AtLeast M.Operation Q.minDiversity (fun o => ∃ e, N.Body e ∧ e ≠ b ∧ Q.disposesExternal b e o)

/-- The pilot I+II model used Unit for operations. It cannot simply
    be recycled as a nonvacuous model of the human-body postulates. -/
theorem bodyPostulatesNeedDistinctOperations
    (P : SixBodyPostulates Q) (h b : M.Thing) (human : N.human h)
    (d : N.directMindObject h b) (body : N.Body b) :
    ∃ p q : M.Operation, p ≠ q := by
  obtain ⟨f,_,inj⟩ := P.post3ExternalReceptivityOfPartsAndWhole h b human d body b (.inl rfl)
  let i : Fin Q.minDiversity := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) P.nontrivialDiversity⟩
  let j : Fin Q.minDiversity := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) P.nontrivialDiversity⟩
  exact ⟨f i,f j,fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val (inj i j h))⟩

end EthicaPartII

#print axioms EthicaPartII.bodyPostulatesNeedDistinctOperations
