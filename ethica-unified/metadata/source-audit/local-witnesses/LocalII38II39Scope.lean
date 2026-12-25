import Ethica.PartII.TaggedExternalScopeModel

namespace EthicaPartII.Audit
open EthicaPartI.Audit

/-- Separate actual reference, complete intrinsic representation, and
    finite access to the complete aspect.  -/
def ii38FeatureIdea (i : IdeaCoordinate) : Prop :=
  i = Sum.inl 3 ∨ i = Sum.inr 4
def ii38MindAccess (i : IdeaCoordinate) (h : Nat) : Prop :=
  taggedEpisode.perceivesOccurrenceIdea h i ∧ i ≠ Sum.inr 4
def ii38QuaMind := ii38MindAccess

theorem taggedII38CommonFeatureNeedNotYieldFiniteAdequacy :
    CommonInFamily taggedEpisode taggedCommon taggedEpisode.Body (4 : Nat) ∧
    taggedParts.bodyPartOf (6 : Nat) (4 : Nat) ∧
    taggedBase.Exists (taggedEpisode.ideaMode (Sum.inr 4 : IdeaCoordinate)) ∧
    taggedEpisode.AdequateIdea (Sum.inr 4 : IdeaCoordinate) ∧
    ii38FeatureIdea (Sum.inl 3) ∧ ii38MindAccess (Sum.inl 3) 3 ∧
    (∀ i h, ii38MindAccess i h ↔ ii38QuaMind i h) ∧
    ¬ (∃ i, ii38FeatureIdea i ∧ ii38MindAccess i 3 ∧ taggedEpisode.AdequateIdea i) := by
  refine ⟨taggedCommonFeature _,⟨rfl,.inr (.inl rfl)⟩,trivial,?_,
    .inl rfl,⟨⟨.inl rfl,rfl⟩,Sum.noConfusion⟩,fun _ _ => Iff.rfl,?_⟩
  · intro _ _
    exact .inl Sum.noConfusion
  · rintro ⟨i,(e| e),access,genuine⟩ <;> subst i
    · exact ((genuine (Sum.inr 99) trivial).elim (fun t => t rfl) (fun t => t rfl))
    · exact access.2 rfl

def ii39RelevantLocally (b : Nat) : Prop := b = 4 ∨ b = 8
def ii39LocalFeature (x : Nat) : Prop := x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8
def ii39LocalCommon : CommonalityVocabulary taggedEpisode where
  hasFeature a x := a = (6 : Nat) ∧ ii39LocalFeature x
  partOf := taggedParts.bodyPartOf
  featureConceivedWhenBearerIs := by
    intro a x w ha _ _
    exact .inr (fun eq => (by decide : (3 : Nat) ≠ 6) (eq.symm.trans ha.1))

theorem ii39LocalFamilyIsCommon :
    CommonInFamily taggedEpisode ii39LocalCommon ii39RelevantLocally (6 : Nat) := by
  have solo : ∀ x, ii39RelevantLocally x → ii39LocalCommon.hasFeature (6 : Nat) x := by
    intro x hx
    exact ⟨rfl,hx.elim Or.inl (fun a => .inr (.inr (.inr (.inr a))))⟩
  refine ⟨solo,?_⟩
  intro x p hx hp
  refine ⟨fun _ => solo x hx,fun _ => ⟨rfl,?_⟩⟩
  rcases hp.2 with e | e | e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr (.inl e)))

def ii39ActualThroughLocalFeature (b e : Nat) (o : Bool) : Prop :=
  taggedMotion.jointlyDeterminesEffect b e o ∧
  ii39LocalCommon.hasFeature (6 : Nat) b ∧ ii39LocalCommon.hasFeature (6 : Nat) e
def ii39FeatureIdea (i : IdeaCoordinate) : Prop := i = Sum.inl 3 ∨ i = Sum.inr 6

theorem taggedII39ActualSharedActionNeedNotGiveAdequacy :
    CommonInFamily taggedEpisode ii39LocalCommon ii39RelevantLocally (6 : Nat) ∧
    taggedEpisode.Body (9 : Nat) ∧ ¬ ii39LocalCommon.hasFeature (6 : Nat) (9 : Nat) ∧
    ii39ActualThroughLocalFeature 4 8 false ∧
    taggedEpisode.occurrenceRepresentedBy (Sum.inl 3 : IdeaCoordinate) (4 : Nat) false ∧
    taggedEpisode.AdequateIdea (Sum.inr 6 : IdeaCoordinate) ∧
    ii39FeatureIdea (Sum.inl 3) ∧ taggedEpisode.perceivesOccurrenceIdea (3 : Nat) (Sum.inl 3 : IdeaCoordinate) ∧
    ¬ (∃ i, ii39FeatureIdea i ∧ taggedEpisode.perceivesOccurrenceIdea (3 : Nat) i ∧ taggedEpisode.AdequateIdea i) := by
  refine ⟨ii39LocalFamilyIsCommon,positiveIsBody 9 (by decide),?_,
    ⟨⟨rfl,rfl⟩,⟨rfl,.inl rfl⟩,⟨rfl,.inr (.inr (.inr (.inr rfl)))⟩⟩,
    ⟨rfl,rfl⟩,?_,.inl rfl,⟨.inl rfl,rfl⟩,?_⟩
  · rintro ⟨_,p⟩
    rcases p with h | h | h | h | h <;> contradiction
  · intro _ _
    exact .inl Sum.noConfusion
  · rintro ⟨i,(e| e),seen,adequate⟩ <;> subst i
    · exact ((adequate (Sum.inr 99) trivial).elim (fun t => t rfl) (fun t => t rfl))
    · rcases seen.1 with h | h | h
      · exact Sum.noConfusion h
      · exact Sum.noConfusion h
      · exact (by decide : (6 : Nat) ≠ 4) (Sum.inr.inj h)

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.taggedII38CommonFeatureNeedNotYieldFiniteAdequacy
#print axioms EthicaPartII.Audit.taggedII39ActualSharedActionNeedNotGiveAdequacy
