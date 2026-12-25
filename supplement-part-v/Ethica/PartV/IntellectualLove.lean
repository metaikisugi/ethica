import Ethica.PartV.IntuitiveKnowledge

namespace EthicaPartV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}

structure IntellectualLove (N : EthicaPartII.Vocabulary M) where
  mindIsFormalCauseQuaEternal : M.Thing → M.Idea → Prop
  contemplatesSelf : M.Thing → M.Idea → Prop
  fulfillmentByUnderstanding : M.Thing → M.Idea → Prop
  seesCauseAsEternal : M.Thing → M.Thing → M.Idea → Prop
  notSolelyImaginedAsPresent : M.Thing → M.Idea → Prop
  hasEternalGround : M.Idea → Prop
  eternalLoveAspect : M.Idea → Prop
  finitePassiveLove : M.Thing → M.Idea → Prop
  infinitePerfection : M.Thing → Prop
  intellectualInfinity : M.Idea → Prop
  representsRestrictedActivity : M.Thing → M.Thing → M.Idea → M.Idea → Prop
  directedToHumanQua : M.Thing → M.Thing → M.Idea → Prop

def IntellectuallyLoves (R : IntellectualLove N) (h g : M.Thing) (i : M.Idea) : Prop :=
  R.fulfillmentByUnderstanding h i ∧ R.seesCauseAsEternal h g i ∧ R.notSolelyImaginedAsPresent h i

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)

theorem V31 {R : EternalAspect T.val.val} (G : AspectKnowledge R) (L : IntellectualLove T.val.val)
    (U : IntuitiveOrder T.val.val) (H : HumanEssenceBridges T.val.val)
    (B : MindConstitutionBridges T.val.val) (P : MindPartBridges T.val.val)
    (B₀ : DerivationBridges T.val.val)
    (h b : S.val.val.Thing) (e start self result : S.val.val.Idea) (ps : List S.val.val.Idea)
    (human : T.val.val.human h) (actual : S.val.val.Exists h) (bodyActual : S.val.val.Exists b)
    (recognizesSelf : G.understandsThingUnderEternity h h self)
    (recognizesBody : G.understandsThingUnderEternity h b start)
    (direct : T.val.val.directMindObject h b)
    (aspect : R.necessityAspectOf e b) (eternal : R.eternallyConceived e)
    (essential : R.contributesToMindEssence e h)
    (step : B₀.followsInMind ps result h) (starting : start ∈ ps)
    (prem : ∀ p ∈ ps, T.val.val.perceivesOccurrenceIdea h p ∧ T.val.val.AdequateIdea p)
    (formal :
      ∀ g, S.val.val.God g → G.knowsGodThrough h g start → T.val.val.AdequateIdea start →
        T.val.val.AdequateIdea result → (G.throughBodilyEssence h b start) →
        U.thirdSource h start result ∧ L.mindIsFormalCauseQuaEternal h result) :
    U.thirdSource h start result ∧ L.mindIsFormalCauseQuaEternal h result := by
  obtain ⟨g,hg,known,_⟩ := V30 S T G h b e start self actual bodyActual
    recognizesSelf recognizesBody direct aspect eternal essential
  obtain ⟨_,adeq⟩ := EthicaPartII.Extended.II40 S T H B P B₀ h human actual ps result step prem
  exact formal g hg known (prem start starting).2 adeq
    (V29 G h b b e start recognizesBody direct aspect eternal essential).2

end Extended

theorem V32 (L : IntellectualLove N) (U : IntuitiveOrder N)
    (h g : M.Thing) (start i : M.Idea)
    (third : U.thirdSource h start i)
    (acquiescence : U.thirdSource h start i → L.contemplatesSelf h i ∧ L.fulfillmentByUnderstanding h i)
    (knowsCause : L.contemplatesSelf h i → L.seesCauseAsEternal h g i) :
    L.contemplatesSelf h i ∧ L.fulfillmentByUnderstanding h i ∧ L.seesCauseAsEternal h g i := by
  obtain ⟨self,joy⟩ := acquiescence third
  exact ⟨self,joy,knowsCause self⟩

theorem V32c (L : IntellectualLove N) (U : IntuitiveOrder N)
    (h g : M.Thing) (start i : M.Idea)
    (third : U.thirdSource h start i)
    (acquiescence : U.thirdSource h start i → L.contemplatesSelf h i ∧ L.fulfillmentByUnderstanding h i)
    (knowsCause : L.contemplatesSelf h i → L.seesCauseAsEternal h g i)
    (realityNotImage : L.seesCauseAsEternal h g i → L.notSolelyImaginedAsPresent h i) :
    IntellectuallyLoves L h g i := by
  obtain ⟨_,joy,understands⟩ := V32 L U h g start i third acquiescence knowsCause
  exact ⟨joy,understands,realityNotImage understands⟩

theorem V33 (L : IntellectualLove N) (U : IntuitiveOrder N)
    (h g : M.Thing) (start i : M.Idea)
    (third : U.thirdSource h start i)
    (formal : L.mindIsFormalCauseQuaEternal h i) (love : IntellectuallyLoves L h g i)
    (sameGround : U.thirdSource h start i → L.mindIsFormalCauseQuaEternal h i → L.hasEternalGround i)
    (inheritsAspect : L.hasEternalGround i → IntellectuallyLoves L h g i → L.eternalLoveAspect i) :
    L.eternalLoveAspect i :=
  inheritsAspect (sameGround third formal) love

theorem necessaryEffectDoesNotByItselfInheritEternalStatus :
    ∃ explains : Bool → Bool → Prop, ∃ eternal : Bool → Prop,
      explains false true ∧ eternal false ∧ ¬ eternal true :=
  ⟨fun x y => x = false ∧ y = true,fun x => x = false,⟨rfl,rfl⟩,rfl,by decide⟩

theorem V34 (W : TemporalMind N) (A : EthicaPartIII.Vocabulary N)
    (h b episode target : M.Thing) (t : M.Time) (db : N.directMindObject h b)
    (marksPresent : A.Suffers h episode → W.imaginesAt h target t) :
    A.Suffers h episode → W.bodyEnduresAt b t :=
  fun suffers => (V21 W h b target t db).1 (marksPresent suffers)

theorem V34c (L : IntellectualLove N) (h g : M.Thing) (i : M.Idea)
    (noOtherClass : L.eternalLoveAspect i → IntellectuallyLoves L h g i ∨ L.finitePassiveLove h i)
    (finiteNotEternal : L.finitePassiveLove h i → ¬ L.eternalLoveAspect i) :
    L.eternalLoveAspect i → IntellectuallyLoves L h g i :=
  fun eternal => (noOtherClass eternal).resolve_right (fun finite => finiteNotEternal finite eternal)

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)

theorem V35 (L : IntellectualLove T.val.val) (g : S.val.val.Thing)
    (hg : S.val.val.God g) (perfect : S.val.val.God g → L.infinitePerfection g)
    (selfSource : ∀ i, T.val.val.comprehensiveIdeaOf i g →
      S.val.val.ExistsNecessarily (T.val.val.ideaMode i) →
      S.val.val.InGod g (T.val.val.ideaMode i) → S.val.val.essenceInvolvesExistence g → L.contemplatesSelf g i ∧ L.seesCauseAsEternal g g i)
    (stableFulfillment : ∀ i, L.infinitePerfection g → L.contemplatesSelf g i →
      L.fulfillmentByUnderstanding g i ∧ L.notSolelyImaginedAsPresent g i ∧ L.intellectualInfinity i) :
    ∃ i, IntellectuallyLoves L g g i ∧ L.intellectualInfinity i := by
  obtain ⟨i,comp,existsNec,inGod⟩ := EthicaPartII.Extended.II03 S T g hg
  obtain ⟨self,ground⟩ := selfSource i comp existsNec inGod (EthicaPartI.Extended.I07 S g hg.1)
  obtain ⟨fulfills,nonimag,infinite⟩ := stableFulfillment i (perfect hg) self
  exact ⟨i,⟨fulfills,ground,nonimag⟩,infinite⟩

theorem V36 (L : IntellectualLove T.val.val)
    (h g : S.val.val.Thing) (i : S.val.val.Idea) (hg : S.val.val.God g)
    (actual : S.val.val.Exists h) (different : h ≠ g) (love : IntellectuallyLoves L h g i)
    (perfect : S.val.val.God g → L.infinitePerfection g)
    (selfSource : ∀ j, T.val.val.comprehensiveIdeaOf j g →
      S.val.val.ExistsNecessarily (T.val.val.ideaMode j) →
      S.val.val.InGod g (T.val.val.ideaMode j) → S.val.val.essenceInvolvesExistence g → L.contemplatesSelf g j ∧ L.seesCauseAsEternal g g j)
    (stableFulfillment : ∀ j, L.infinitePerfection g → L.contemplatesSelf g j →
      L.fulfillmentByUnderstanding g j ∧ L.notSolelyImaginedAsPresent g j ∧ L.intellectualInfinity j)
    (reifiesModeIntoAspect : S.val.val.isAffectionOf h g → S.val.val.InGod g h ∧ S.val.val.ConceivedThroughGod g h)
    (asPart : ∀ j, S.val.val.InGod g h → S.val.val.ConceivedThroughGod g h →
      IntellectuallyLoves L h g i → IntellectuallyLoves L g g j → L.intellectualInfinity j →
      L.representsRestrictedActivity h g i j) :
    ∃ j, IntellectuallyLoves L g g j ∧ L.intellectualInfinity j ∧ L.representsRestrictedActivity h g i j := by
  obtain ⟨j,divineLove,infinite⟩ := V35 S T L g hg perfect selfSource stableFulfillment
  obtain ⟨d,hd,each⟩ := EthicaPartI.Extended.I25c S
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 S
  have ac := S.property.b13ActualCaseAdmissible
  have aG := EthicaPartI.Extended.I11GivenCandidate S g hg S.val.val.actualCase ac
  have aD := EthicaPartI.Extended.I11GivenCandidate S d hd S.val.val.actualCase ac
  have same := (unique d aD hd.1).trans (unique g aG hg.1).symm
  have difD : h ≠ d := fun eq => different (eq.trans same)
  have mode := (each h actual difD).1
  have ⟨inside,through⟩ := reifiesModeIntoAspect (same ▸ mode)
  exact ⟨j,divineLove,infinite,asPart j inside through love divineLove infinite⟩

theorem V36c (L : IntellectualLove T.val.val) (h g : S.val.val.Thing)
    (i j : S.val.val.Idea) (sameActivityUnderAspect : L.representsRestrictedActivity h g i j)
    (directedReading : L.representsRestrictedActivity h g i j → L.directedToHumanQua g h i) :
    L.directedToHumanQua g h i := directedReading sameActivityUnderAspect

end Extended
end EthicaPartV
#print axioms EthicaPartV.Extended.V31
#print axioms EthicaPartV.V32
#print axioms EthicaPartV.V32c
#print axioms EthicaPartV.V33
#print axioms EthicaPartV.V34
#print axioms EthicaPartV.V34c
#print axioms EthicaPartV.Extended.V35
#print axioms EthicaPartV.Extended.V36
#print axioms EthicaPartV.Extended.V36c
