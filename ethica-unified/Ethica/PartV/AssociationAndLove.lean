import Ethica.PartV.AffectStrength

namespace EthicaPartV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : EthicaPartIV.Vocabulary A}

structure Recurrence (M : EthicaPartI) where
  revivals : M.Thing → M.Thing → List M.Time
  associatedImages : M.Thing → M.Thing → M.Thing → Prop
  holdsTogether : M.Thing → M.Thing → M.Thing → M.Time → Prop
  commonClarityCue : M.Thing → M.Thing → Prop
  b12AddedExposuresGiveJointAttention : ∀ h ordinary clear x,
    commonClarityCue h clear → (revivals h ordinary).length < (revivals h clear).length →
    ∃ t, holdsTogether h x clear t
  b12JointAttentionCanBindImages : ∀ h x cue t, holdsTogether h x cue t → associatedImages h x cue

theorem V11 (F : Recurrence M) (h old fresh : M.Thing) (t : M.Time)
    (distinctOpportunity : t ∉ F.revivals h old)
    (adds : F.revivals h fresh = t :: F.revivals h old)
    (baseForces : List Nat) (increment : Nat) (contributes : 0 < increment) :
    (F.revivals h old).length < (F.revivals h fresh).length ∧
    combinedForce baseForces < combinedForce (increment :: baseForces) ∧
      t ∈ F.revivals h fresh ∧ t ∉ F.revivals h old := by
  refine ⟨?_,V08 baseForces increment contributes,?_,distinctOpportunity⟩
  · rw [adds]; simp
  · rw [adds]; simp

theorem V12 (F : Recurrence M) (h ordinary clear x : M.Thing) (t : M.Time)
    (clearer : F.commonClarityCue h clear)
    (newTime : t ∉ F.revivals h ordinary)
    (adds : F.revivals h clear = t :: F.revivals h ordinary) :
    F.associatedImages h x clear := by
  have frequency := (V11 F h ordinary clear t newTime adds [] 1 (by decide)).1
  obtain ⟨atTime,joint⟩ := F.b12AddedExposuresGiveJointAttention h ordinary clear x clearer frequency
  exact F.b12JointAttentionCanBindImages h x clear atTime joint

theorem V13 (F : Recurrence M) (h old fresh other : M.Thing) (t : M.Time)
    (addsLink : F.associatedImages h fresh other) (newTime : t ∉ F.revivals h old)
    (recallLaw : F.associatedImages h fresh other → t ∉ F.revivals h old →
      F.revivals h fresh = t :: F.revivals h old) :
    (F.revivals h old).length < (F.revivals h fresh).length :=
  (V11 F h old fresh t newTime (recallLaw addsLink newTime) [] 1 (by decide)).1

theorem extraCueCanDuplicateAnExistingRevival :
    ∃ times : Bool → List Nat, times true = times false ∧ (times true).length = 1 :=
  ⟨fun _ => [1],rfl,rfl⟩

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)

theorem V14 (W : BodyMotion T.val.val) (L : InteractionLaws W)
    (C : AffectionContent W) (G : CommonalityVocabulary T.val.val)
    (K : CommonNotionBridges T.val.val G C)
    (family : S.val.val.Thing → Prop) (a b e h : S.val.val.Thing)
    (o : S.val.val.Operation) (i : S.val.val.Idea)
    (shared : CommonInFamily T.val.val G family a) (fb : family b) (fe : family e)
    (joint : W.jointlyDeterminesEffect b e o) (relevant : K.actsThroughFeature b e o a)
    (repr : T.val.val.occurrenceRepresentedBy i b o) (seen : T.val.val.perceivesOccurrenceIdea h i)
    (actual : S.val.val.Exists e)
    (refersToIdeaOfGod : S.val.val.Idea → S.val.val.Idea → S.val.val.Thing → Prop)
    (bridge : ∀ g k, S.val.val.God g → S.val.val.ConceivedThroughGod g e →
      K.isIdeaOfFeature k a → T.val.val.perceivesOccurrenceIdea h k →
      T.val.val.AdequateIdea k → refersToIdeaOfGod i k g) :
    ∃ g k, S.val.val.God g ∧ T.val.val.AdequateIdea k ∧ refersToIdeaOfGod i k g := by
  obtain ⟨g,hg,_,each,_⟩ := EthicaPartI.Extended.I15 S
  obtain ⟨k,feature,accessible,adequate⟩ :=
    V04 S T W L C G K family a b e h o i shared fb fe joint relevant repr seen
  exact ⟨g,k,hg,adequate,bridge g k hg (each e actual).2 feature accessible adequate⟩
end Extended

section
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}

theorem V15 (R : SelfReflection D) (h g x y : M.Thing) (t : M.Time) (lo hi : Nat)
    (deeper : lo < hi) (low : R.contemplatesPower h x lo t) (high : R.contemplatesPower h y hi t)
    (fromGodLow : E.attributesExternally h g x t) (fromGodHigh : E.attributesExternally h g y t) :
    LoveByEpisode D h g x t ∧ LoveByEpisode D h g y t ∧
      D.signedContribution h x t < D.signedContribution h y t := by
  obtain ⟨lowJoy,highJoy,growth⟩ := R.III53 h x y lo hi t deeper low high
  exact ⟨⟨lowJoy,fromGodLow⟩,⟨highJoy,fromGodHigh⟩,growth⟩

theorem V16 (R : SelfReflection D) (F : Recurrence M) (h g x y rival : M.Thing)
    (t added : M.Time) (lo hi : Nat)
    (deeper : lo < hi) (low : R.contemplatesPower h x lo t) (high : R.contemplatesPower h y hi t)
    (fromGodLow : E.attributesExternally h g x t) (fromGodHigh : E.attributesExternally h g y t)
    (occasions : F.revivals h y = added :: F.revivals h rival)
    (newOccasion : added ∉ F.revivals h rival) (rivalForces : List Nat) (newForce : Nat) (positive : 0 < newForce) :
    LoveByEpisode D h g y t ∧ (F.revivals h rival).length < (F.revivals h y).length ∧
      combinedForce rivalForces < combinedForce (newForce :: rivalForces) := by
  have love := V15 R h g x y t lo hi deeper low high fromGodLow fromGodHigh
  obtain ⟨freq,occupies,_⟩ := V11 F h rival y added newOccasion occasions rivalForces newForce positive
  exact ⟨love.2.1,freq,occupies⟩

structure DivineAffectScope (D : AssociatedPower E) (A : EthicaPartIII.Vocabulary N) where
  alterationAsGod : M.Thing → M.Thing → M.Time → Prop
  belongsToDivineScope : M.Thing → M.Idea → Prop
  b17PassionRequiresInadequateIdea :
    ∀ g e, A.Suffers g e → ∃ i, belongsToDivineScope g i ∧ ¬ N.AdequateIdea i
  b17JoyOrSadnessRequiresAnAlteration : ∀ g e t, D.Benefit g e t ∨ D.Harm g e t → alterationAsGod g e t
end

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}
variable {A : EthicaPartIII.Vocabulary T.val.val}

theorem V17 (R : TruthBridges T.val.val) (F : DivineAffectScope D A)
    (g e : S.val.val.Thing) (t : S.val.val.Time) (hg : S.val.val.God g)
    (divineScope : ∀ i, F.belongsToDivineScope g i → R.referredToGodAsComplete i)
    (adequacyHere : ∀ i, R.referredToGodAsComplete i → S.val.val.isTrueIdea i → T.val.val.AdequateIdea i)
    (difference : F.alterationAsGod g e t → ∃ w v a,
      S.val.val.isCase w ∧ S.val.val.isCase v ∧ S.val.val.AttributeOf a g ∧
      S.val.val.attributeExpressedInCase w a g ∧ ¬ S.val.val.attributeExpressedInCase v a g) :
    ¬ A.Suffers g e ∧ ¬ D.Benefit g e t ∧ ¬ D.Harm g e t := by
  have noChange (change : F.alterationAsGod g e t) : False := by
    obtain ⟨w,v,a,hw,hv,ag,seen,absent⟩ := difference change
    exact absent (((EthicaPartI.Extended.I20c2 S g hg w v hw hv).2 a ag).mp seen)
  refine ⟨?_,fun good => noChange (F.b17JoyOrSadnessRequiresAnAlteration g e t (.inl good)),
    fun bad => noChange (F.b17JoyOrSadnessRequiresAnAlteration g e t (.inr bad))⟩
  intro pass
  obtain ⟨i,sameScope,confused⟩ := F.b17PassionRequiresInadequateIdea g e pass
  have inScope := divineScope i sameScope
  exact confused (adequacyHere i inScope (EthicaPartII.Extended.II32 S T R i inScope))

theorem V17c (R : TruthBridges T.val.val) (F : DivineAffectScope D A)
    (g x : S.val.val.Thing) (t : S.val.val.Time) (hg : S.val.val.God g)
    (divineScope : ∀ i, F.belongsToDivineScope g i → R.referredToGodAsComplete i)
    (adequacyHere : ∀ i, R.referredToGodAsComplete i → S.val.val.isTrueIdea i → T.val.val.AdequateIdea i)
    (difference : ∀ e, F.alterationAsGod g e t → ∃ w v a,
      S.val.val.isCase w ∧ S.val.val.isCase v ∧ S.val.val.AttributeOf a g ∧
      S.val.val.attributeExpressedInCase w a g ∧ ¬ S.val.val.attributeExpressedInCase v a g) :
    ¬ D.Loves g x t ∧ ¬ D.Hates g x t :=
  ⟨fun ⟨e,joy,_⟩ => (V17 S T R F g e t hg divineScope adequacyHere (difference e)).2.1 joy,
    fun ⟨e,sadness,_⟩ => (V17 S T R F g e t hg divineScope adequacyHere (difference e)).2.2 sadness⟩
end Extended
end EthicaPartV

#print axioms EthicaPartV.V11
#print axioms EthicaPartV.V12
#print axioms EthicaPartV.V13
#print axioms EthicaPartV.Extended.V14
#print axioms EthicaPartV.V15
#print axioms EthicaPartV.V16
#print axioms EthicaPartV.Extended.V17
#print axioms EthicaPartV.Extended.V17c
