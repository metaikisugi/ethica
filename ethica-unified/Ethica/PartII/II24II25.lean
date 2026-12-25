import Ethica.PartII.II22II23

namespace EthicaPartII
variable {M : EthicaPartI} {N : Vocabulary M} {V : BodyMotion N}

/-- Relative explanatory completeness in one accessible idea context.
    This audit notion is not the monadic D4 adequacy of a particular
    idea or a count of how many parts it portrays. -/
structure ExplanationScope (N : Vocabulary M) where
  requiredToExplain : M.Thing → M.Thing → Prop
  availableInIdea : M.Idea → M.Thing → Prop

def AdequatelyExplains (E : ExplanationScope N) (i : M.Idea) (x : M.Thing) : Prop :=
  ∀ c, E.requiredToExplain x c → E.availableInIdea i c

structure PartScopeBridges (Q : HumanBodyVocabulary V) (E : ExplanationScope N) : Type 1 where
  Role : Type
  componentKind : M.Thing → Nat
  nestedPartOf : M.Thing → M.Thing → Prop
  b24NestedPartCanLeaveWithoutChangeOfComponentForm :
    ∀ (b p : M.Thing), N.Body b → Q.bodyPartOf p b →
      ∃ (subpart : M.Thing) (old new : BodyOrganization M Role) (r : Role),
        nestedPartOf subpart p ∧ old.occupant r = subpart ∧ new.occupant r ≠ subpart ∧
          Organization.SameTypeAtEachRole componentKind old new ∧ Organization.SameUnion old new
  b24DivineIdeaOfPartHasFormalState :
    ∀ g root b p, M.God g → N.comprehensiveIdeaOf root g →
      N.Body b → Q.bodyPartOf p b →
      ∃ i o, M.ideatum i = .existence p ∧ M.FiniteDeterminate p ∧
        M.DeterminateIn M.actualCase (N.ideaMode i) o
  b24IndependentHistoryNotAvailableFromWhole :
    ∀ (b p : M.Thing) (j : M.Idea) (subpart : M.Thing) (old new : BodyOrganization M Role) (r : Role)
      (i : M.Idea) (q : OperativeIdeaState N M.actualCase),
      Q.bodyPartOf p b → M.ideatum j = .existence b →
      nestedPartOf subpart p → old.occupant r = subpart → new.occupant r ≠ subpart → Organization.SameForm old new →
      M.ideatum i = .existence p →
      M.causes (N.ideaMode q.val.1) (.existence (N.ideaMode i)) →
      ∃ c, M.ideatum q.val.1 = .existence c ∧ E.requiredToExplain p c ∧ ¬ E.availableInIdea j c

structure ExternalScopeBridges (C : AffectionContent V) (E : ExplanationScope N) : Prop where
  b25ExternalBodyHasIndependentlyCausedIdea :
    ∀ b e o i, V.jointlyDeterminesEffect b e o → N.occurrenceRepresentedBy i b o →
      ∃ j op, M.ideatum j = .existence e ∧ M.FiniteDeterminate e ∧
        M.DeterminateIn M.actualCase (N.ideaMode j) op
  b25ExternalHistoryNotAvailableFromInteraction :
    ∀ (e : M.Thing) (i j : M.Idea) (q : OperativeIdeaState N M.actualCase),
      C.ideaInvolvesBodyNature i e → M.ideatum j = .existence e →
      M.causes (N.ideaMode q.val.1) (.existence (N.ideaMode j)) →
      ∃ c, E.requiredToExplain e c ∧ ¬ E.availableInIdea i c

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem II24 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (W : BodyMotion T.val.val) (Q : HumanBodyVocabulary W)
    (E : ExplanationScope T.val.val) (A : PartScopeBridges Q E)
    (h g : S.val.val.Thing) (hh : T.val.val.human h) (actual : S.val.val.Exists h)
    (hg : S.val.val.God g) :
    ∃ b j, T.val.val.directMindObject h b ∧ T.val.val.primaryIdeaFor j h ∧
      S.val.val.ideatum j = .existence b ∧
      ∀ p, Q.bodyPartOf p b → ¬ AdequatelyExplains E j p := by
  obtain ⟨b,_,j,body,_,_,hp,rj,db,_⟩ := II13 S T H B P F O D h g hh actual hg
  obtain ⟨root,full,_,_⟩ := II03 S T g hg
  refine ⟨b,j,db,hp,rj,?_⟩
  intro p part complete
  obtain ⟨subpart,old,new,r,nested,past,gone,sameKind,sameUnion⟩ := A.b24NestedPartCanLeaveWithoutChangeOfComponentForm b p body part
  have sameForm := Organization.lemma4RolePreservingReplacement A.componentKind old new ⟨sameKind,sameUnion⟩
  obtain ⟨i,o,ri,fi,oper⟩ := A.b24DivineIdeaOfPartHasFormalState g root b p hg full body part
  let z : OperativeIdeaState T.val.val S.val.val.actualCase := ⟨(i,o),⟨p,ri,fi⟩,oper⟩
  obtain ⟨q,_,cause,_⟩ := II09OneStep S T F _ S.property.b13ActualCaseAdmissible z
  obtain ⟨c,_,required,notAvailable⟩ :=
    A.b24IndependentHistoryNotAvailableFromWhole b p j subpart old new r i q part rj nested past gone sameForm ri cause
  exact notAvailable (complete c required)

theorem II25 (F : FiniteIdeaBridges T.val.val) (W : BodyMotion T.val.val)
    (L : InteractionLaws W) (C : AffectionContent W) (E : ExplanationScope T.val.val)
    (A : ExternalScopeBridges C E) (b e : S.val.val.Thing) (o : S.val.val.Operation)
    (i : S.val.val.Idea) (effect : W.jointlyDeterminesEffect b e o)
    (repr : T.val.val.occurrenceRepresentedBy i b o) :
    C.ideaInvolvesBodyNature i e ∧ ¬ AdequatelyExplains E i e := by
  have partialEvidence := (II16 S T W L C b e o i effect repr).2
  obtain ⟨j,p,rj,finite,oper⟩ := A.b25ExternalBodyHasIndependentlyCausedIdea b e o i effect repr
  let z : OperativeIdeaState T.val.val S.val.val.actualCase := ⟨(j,p),⟨e,rj,finite⟩,oper⟩
  obtain ⟨q,_,edge,_⟩ := II09OneStep S T F _ S.property.b13ActualCaseAdmissible z
  obtain ⟨c,needed,missing⟩ := A.b25ExternalHistoryNotAvailableFromInteraction e i j q partialEvidence rj edge
  exact ⟨partialEvidence,fun all => missing (all c needed)⟩

end Extended

/-- Independent explanatory factors are not decided by having an
    interaction. The same involvement observation is compatible with
    either availability or nonavailability of a required explanation. -/
theorem involvementDoesNotDecideAvailability :
    ∃ observed a₁ a₂ : Bool → Prop,
      observed false ∧ a₁ true ∧ ¬ a₂ true :=
  ⟨fun i => i = false,fun _ => True,fun i => i = false,rfl,trivial,Bool.noConfusion⟩

end EthicaPartII
#print axioms EthicaPartII.Extended.II24
#print axioms EthicaPartII.Extended.II25
