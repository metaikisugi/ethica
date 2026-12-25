import Ethica.PartV.GodAndDuration

namespace EthicaPartV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : EthicaPartIV.Vocabulary A} {C : ConatusVocabulary A}
variable {K : EthicaPartIV.PracticalEssence V C}

structure IntuitiveOrder (N : EthicaPartII.Vocabulary M) where
  divineContent : M.Thing → List M.Attribute → Nat
  resolvedMode : M.Thing → M.Thing → M.Attribute → Prop
  b24NewCognitiveAspect : ∀ h x a past, resolvedMode h x a →
    a ∉ past → divineContent h past < divineContent h (a :: past)
  aptitude : M.Thing → M.Thing → Nat
  effortForThird : M.Thing → M.Thing → Nat
  b26DeterminationCarriesAptitudeOrder :
    ∀ h x y, aptitude h x < aptitude h y → effortForThird h x < effortForThird h y
  thirdSource : M.Thing → M.Idea → M.Idea → Prop
  desiresIntuitiveThrough : M.Thing → M.Idea → Prop
  b28AnIntuitiveGroundMustBeAdequate :
    ∀ h src, desiresIntuitiveThrough h src → N.AdequateIdea src

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)

theorem V24 (G : IntuitiveOrder T.val.val) (h x : S.val.val.Thing)
    (past : List S.val.val.Attribute) (ax : S.val.val.Exists x)
    (nongod : ∀ g, S.val.val.God g → x ≠ g)
    (recognizesNewInThisCase : ∀ g a, S.val.val.God g → S.val.val.AttributeOf a g →
      S.val.val.expressesAttributeDeterminately x a → G.resolvedMode h x a ∧ a ∉ past) :
    ∃ a, G.resolvedMode h x a ∧ G.divineContent h past < G.divineContent h (a :: past) := by
  obtain ⟨g,hg,treat⟩ := EthicaPartI.Extended.I25c S
  obtain ⟨_,a,ag,_,expression⟩ := treat x ax (nongod g hg)
  obtain ⟨resolves,fresh⟩ := recognizesNewInThisCase g a hg ag expression
  exact ⟨a,resolves,G.b24NewCognitiveAspect h x a past resolves fresh⟩

variable {A : EthicaPartIII.Vocabulary T.val.val} {V : EthicaPartIV.Vocabulary A}
variable {C : ConatusVocabulary A} {K : EthicaPartIV.PracticalEssence V C}

theorem V25 (U : EthicaPartIV.Understanding V C K) (B : C.ConatusBridges)
    (G : EthicaPartIV.HighestUnderstanding U)
    (h : S.val.val.Thing) (actual : S.val.val.Exists h) (human : T.val.val.human h)
    (nongod : ∀ g, S.val.val.God g → h ≠ g)
    (thirdKind : S.val.val.Thing → S.val.val.Idea → Prop)
    (covers : ∀ g e i, S.val.val.God g → V.VirtuousPower h e → S.val.val.ideatum i = .existence g →
      T.val.val.AdequateIdea i → thirdKind e i) :
    ∃ e i, V.VirtuousPower h e ∧ thirdKind e i ∧
      ∀ x, V.VirtuousPower h x → G.knowledgeObject h x → G.virtueRank h x ≤ G.virtueRank h e := by
  obtain ⟨g,e,i,hg,_,virt,rep,_,adequate,_,top⟩ :=
    EthicaPartIV.Extended.IV28 S T U B G h human actual nongod
  exact ⟨e,i,virt,covers g e i hg virt rep adequate,top⟩

theorem V28 (R : IntuitiveOrder T.val.val) (F : KnowledgeRoutes T.val.val)
    (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (D : DerivationBridges T.val.val)
    (h : S.val.val.Thing) (human : T.val.val.human h) (actual : S.val.val.Exists h)
    (contrasts : ∀ i, IsKind T.val.val F h i .first → ¬ T.val.val.AdequateIdea i)
    (ps : List S.val.val.Idea) (q i₂ : S.val.val.Idea)
    (second : IsKind T.val.val F h i₂ .second) (has : i₂ ∈ ps) (step : D.followsInMind ps q h)
    (prem : ∀ p ∈ ps, T.val.val.perceivesOccurrenceIdea h p ∧ T.val.val.AdequateIdea p)
    (recognized : T.val.val.perceivesOccurrenceIdea h q → T.val.val.AdequateIdea q →
      IsKind T.val.val F h q .third ∧ R.thirdSource h i₂ q ∧ R.desiresIntuitiveThrough h i₂) :
    (∀ i, IsKind T.val.val F h i .first → ¬ R.desiresIntuitiveThrough h i) ∧
    (IsKind T.val.val F h i₂ .second ∧ i₂ ∈ ps ∧ IsKind T.val.val F h q .third ∧
      R.thirdSource h i₂ q ∧ R.desiresIntuitiveThrough h i₂) := by
  have ⟨seen,adequate⟩ := EthicaPartII.Extended.II40 S T H B P D h human actual ps q step prem
  exact ⟨fun i first desire => contrasts i first (R.b28AnIntuitiveGroundMustBeAdequate h i desire),
    second,has,recognized seen adequate⟩

end Extended

theorem V26 (R : IntuitiveOrder N) (h x y : M.Thing)
    (raises : R.aptitude h x < R.aptitude h y) : R.effortForThird h x < R.effortForThird h y :=
  R.b26DeterminationCarriesAptitudeOrder h x y raises

theorem greaterCapacityNeedNotBeGreaterMotivation :
    ∃ capacity motivation : Bool → Nat, capacity false < capacity true ∧ motivation false = motivation true :=
  ⟨fun b => if b then 2 else 1,fun _ => 1,by decide,rfl⟩

section
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}

theorem V27 (R : SelfReflection D) (F : EthicaPartIV.Reflection R)
    (h ordinary intuitive : M.Thing) (t : M.Time)
    (low high : Nat) (deeper : low < high)
    (lessClear : R.contemplatesPower h ordinary low t) (clearest : R.contemplatesPower h intuitive high t)
    (throughReason : F.rationalOrigin h intuitive t)
    (reflectsOnOwnPower : M.Thing → Prop) (adequateReflects : reflectsOnOwnPower intuitive)
    (maximalClarity : ∀ y m, F.isSelfContentment h y t → R.contemplatesPower h y m t → m ≤ high)
    (onlyRationalAtHighest : ∀ y m, F.isSelfContentment h y t → R.contemplatesPower h y m t →
      ¬ F.rationalOrigin h y t → m < high) :
    reflectsOnOwnPower intuitive ∧ D.Benefit h intuitive t ∧
      D.signedContribution h ordinary t < D.signedContribution h intuitive t ∧
      ∀ x, F.isSelfContentment h x t →
        D.signedContribution h x t ≤ D.signedContribution h intuitive t := by
  have compared := R.III53 h ordinary intuitive low high t deeper lessClear clearest
  have top := EthicaPartIV.IV52 R F h intuitive t high clearest throughReason maximalClarity onlyRationalAtHighest
  exact ⟨adequateReflects,compared.2.1,compared.2.2,top.2.1⟩

end

structure AspectKnowledge (R : EternalAspect N) where
  understandsThingUnderEternity : M.Thing → M.Thing → M.Idea → Prop
  throughBodilyDuration : M.Thing → M.Thing → M.Idea → Prop
  throughBodilyEssence : M.Thing → M.Thing → M.Idea → Prop
  knowsGodThrough : M.Thing → M.Thing → M.Idea → Prop
  knowsInGodAndThrough : M.Thing → M.Thing → M.Idea → Prop
  b29TemporalGroundAloneCannotExplainThisNecessity :
    ∀ h x i, understandsThingUnderEternity h x i → throughBodilyDuration h x i → False
  b29ExhaustiveConstitutiveRoutes :
    ∀ h x b e i, understandsThingUnderEternity h x i → N.directMindObject h b →
      R.necessityAspectOf e b → R.eternallyConceived e → R.contributesToMindEssence e h →
      throughBodilyDuration h x i ∨ throughBodilyEssence h x i
  b30RecognizingDivineDependenceInSameIdea :
    ∀ h b g i j, M.God g → understandsThingUnderEternity h h j →
      understandsThingUnderEternity h b i → throughBodilyEssence h b i →
      M.InGod g h → M.ConceivedThroughGod g h → M.ConceivedThroughGod g b →
      knowsGodThrough h g i ∧ knowsInGodAndThrough h g i

/-- V29 tests only cases with a directly owned body and a matching
necessity aspect. An extra unmatchable contribution is invisible to
those tests; all cognitive and temporal predicates remain fixed. -/
def V23CarryAspectKnowledgeWithUnmatchedPair
    {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
    (E : EternalAspect N) (K : AspectKnowledge E) (j : M.Idea) (k : M.Thing)
    (unmatched : ¬ ∃ b, N.directMindObject k b ∧ E.necessityAspectOf j b) :
    AspectKnowledge (E.V23AllowOnePair j k) where
  understandsThingUnderEternity := K.understandsThingUnderEternity
  throughBodilyDuration := K.throughBodilyDuration
  throughBodilyEssence := K.throughBodilyEssence
  knowsGodThrough := K.knowsGodThrough
  knowsInGodAndThrough := K.knowsInGodAndThrough
  b29TemporalGroundAloneCannotExplainThisNecessity := K.b29TemporalGroundAloneCannotExplainThisNecessity
  b29ExhaustiveConstitutiveRoutes := by
    intro h x b e i sees own aspect eternal contribution
    rcases contribution with known | ⟨he,hh⟩
    · exact K.b29ExhaustiveConstitutiveRoutes h x b e i sees own aspect eternal known
    · subst e; subst h
      exact (unmatched ⟨b,own,aspect⟩).elim
  b30RecognizingDivineDependenceInSameIdea := K.b30RecognizingDivineDependenceInSameIdea

theorem V29 {R : EternalAspect N} (B : AspectKnowledge R) (h x b : M.Thing) (e i : M.Idea)
    (recognizes : B.understandsThingUnderEternity h x i) (direct : N.directMindObject h b)
    (aspect : R.necessityAspectOf e b) (eternal : R.eternallyConceived e)
    (essential : R.contributesToMindEssence e h) :
    ¬ B.throughBodilyDuration h x i ∧ B.throughBodilyEssence h x i := by
  have noDuration := B.b29TemporalGroundAloneCannotExplainThisNecessity h x i recognizes
  exact ⟨noDuration,(B.b29ExhaustiveConstitutiveRoutes h x b e i recognizes direct aspect eternal essential).resolve_left noDuration⟩

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)

theorem V29FromMindEssence {R : EternalAspect T.val.val} (U : AspectKnowledge R)
    (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (h g x : S.val.val.Thing) (i : S.val.val.Idea) (human : T.val.val.human h)
    (actual : S.val.val.Exists h) (hg : S.val.val.God g)
    (proper : ∀ b, T.val.val.Body b → ∀ deity, S.val.val.God deity → b ≠ deity)
    (recognizes : U.understandsThingUnderEternity h x i) :
    ¬ U.throughBodilyDuration h x i ∧ U.throughBodilyEssence h x i := by
  obtain ⟨b,e,direct,_,aspect,eternal,essential⟩ :=
    V23 S T R H B P F O D h g human actual hg proper
  exact V29 U h x b e i recognizes direct aspect eternal essential

theorem V30 {R : EternalAspect T.val.val} (B : AspectKnowledge R)
    (h b : S.val.val.Thing) (e i j : S.val.val.Idea)
    (currentMind : S.val.val.Exists h) (actualBody : S.val.val.Exists b)
    (recognizesSelf : B.understandsThingUnderEternity h h j)
    (recognizes : B.understandsThingUnderEternity h b i) (direct : T.val.val.directMindObject h b)
    (aspect : R.necessityAspectOf e b) (eternal : R.eternallyConceived e)
    (essential : R.contributesToMindEssence e h) :
    ∃ g, S.val.val.God g ∧ B.knowsGodThrough h g i ∧ B.knowsInGodAndThrough h g i := by
  obtain ⟨g,hg,_,conception,_⟩ := EthicaPartI.Extended.I15 S
  have scope := (V29 B h b b e i recognizes direct aspect eternal essential).2
  obtain ⟨inGod,through⟩ := conception h currentMind
  exact ⟨g,hg,B.b30RecognizingDivineDependenceInSameIdea h b g i j hg recognizesSelf recognizes scope inGod through
    (conception b actualBody).2⟩
end Extended

end EthicaPartV
#print axioms EthicaPartV.Extended.V24
#print axioms EthicaPartV.Extended.V25
#print axioms EthicaPartV.V26
#print axioms EthicaPartV.V27
#print axioms EthicaPartV.Extended.V28
#print axioms EthicaPartV.V29
#print axioms EthicaPartV.Extended.V30
#print axioms EthicaPartV.Extended.V29FromMindEssence

#print axioms EthicaPartV.V23CarryAspectKnowledgeWithUnmatchedPair
