import Ethica.PartIV.RationalDesire

namespace EthicaPartIV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : Vocabulary A}

structure TemporalReason (N : EthicaPartII.Vocabulary M) where
  rationalAspect : M.Thing → M.Idea → TimeReference → Prop
  validTarget : M.Idea → M.Thing → Prop
  contentMatch : M.Idea → M.Idea → Prop
  rationalResponse : M.Thing → M.Idea → Nat
  contentCode : M.Idea → Nat
  certitude : M.Thing → M.Idea → Nat
  responseFrom : Nat → Nat → Nat
  b62MatchedContentHasOneCode : ∀ i j, contentMatch i j → contentCode i = contentCode j
  b62AdequateViewsHaveOneDegreeOfCertitude :
    ∀ h x i j u v, rationalAspect h i u → rationalAspect h j v →
      validTarget i x → validTarget j x → contentMatch i j → N.AdequateIdea i → N.AdequateIdea j →
      certitude h i = certitude h j
  b62RationalAspectDependsOnContentAndCertitude :
    ∀ h i u, rationalAspect h i u → rationalResponse h i = responseFrom (contentCode i) (certitude h i)

theorem IV62 (R : TemporalReason N) (h x : M.Thing) (i j : M.Idea) (u v : TimeReference)
    (ri : R.rationalAspect h i u) (rj : R.rationalAspect h j v)
    (xi : R.validTarget i x) (xj : R.validTarget j x) (same : R.contentMatch i j)
    (ai : N.AdequateIdea i) (aj : N.AdequateIdea j) :
    R.rationalResponse h i = R.rationalResponse h j := by
  rw [R.b62RationalAspectDependsOnContentAndCertitude h i u ri,
      R.b62RationalAspectDependsOnContentAndCertitude h j v rj,
      R.b62MatchedContentHasOneCode i j same,
      R.b62AdequateViewsHaveOneDegreeOfCertitude h x i j u v ri rj xi xj same ai aj]

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}
variable {A : EthicaPartIII.Vocabulary T.val.val} {C : ConatusVocabulary A}
variable (U : AgencyBridges T.val.val A)

theorem IV63 (X : ActiveAffectBridges D U C)
    (h episode : S.val.val.Thing) (t : S.val.val.Time)
    (fear : D.HasKind .sadness h episode t)
    (rational : Prop) (sameMotive : rational → A.Acts h episode) : ¬ rational := by
  intro guides
  cases EthicaPartIII.Extended.III59 S T A U C X h episode t .sadness fear (sameMotive guides) with
  | inl eq => cases eq
  | inr eq => cases eq

/-- The relevant idea is the one through which this very sadness is produced.
    Adequacy of some other idea of the observer does not contradict it. -/
theorem IV64 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (X : ActiveAffectBridges D U C)
    (h episode : S.val.val.Thing) (t : S.val.val.Time) (i : S.val.val.Idea)
    (human : T.val.val.human h) (actual : S.val.val.Exists h)
    (seen : T.val.val.perceivesOccurrenceIdea h i)
    (origin : U.causedThroughIdea h i episode) (feltBad : D.Harm h episode t) :
    ¬ T.val.val.AdequateIdea i := by
  have passive := X.b59SadnessReducesCapacityAsPassion h episode t feltBad
  have givesAct := ((EthicaPartIII.Extended.III01 S T A U H B P h human actual i seen).2 episode origin).1
  exact fun adequate =>
    A.actionAndPassionCannotBeSameEffectInSameScope h episode (givesAct adequate) passive

theorem IV64c (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (X : ActiveAffectBridges D U C)
    (h episode : S.val.val.Thing) (t : S.val.val.Time) (i : S.val.val.Idea)
    (human : T.val.val.human h) (actual : S.val.val.Exists h)
    (seen : T.val.val.perceivesOccurrenceIdea h i) (origin : U.causedThroughIdea h i episode)
    (allAdequate : ∀ j, T.val.val.perceivesOccurrenceIdea h j → T.val.val.AdequateIdea j) :
    ¬ D.Harm h episode t :=
  fun felt => IV64 S T U H B P X h episode t i human actual seen origin felt (allAdequate i seen)

end Extended

/-- Numerically comparing dates is not part of an invariant necessary truth. -/
theorem necessaryDescriptionDoesNotFixPerceivedTiming :
    ∃ necessity : Bool → Prop, ∃ feeling : Bool → Nat,
      necessity true ∧ necessity false ∧ feeling true ≠ feeling false :=
  ⟨fun _ => True,fun b => if b then 2 else 0,trivial,trivial,by decide⟩

structure Deliberation (M : EthicaPartI) where
  goodTarget : M.Thing → M.Thing → Prop
  preventsBadAsSideEffect : M.Thing → M.Thing → M.Thing → Prop
  wantsDirectly : M.Thing → M.Thing → Prop
  avoidsIndirectly : M.Thing → M.Thing → Prop
  b63cGoodIsDirectTarget : ∀ h x, goodTarget h x → wantsDirectly h x
  b63cAvoidanceFollowsFromSamePursuit :
    ∀ h x z, wantsDirectly h x → preventsBadAsSideEffect h x z → avoidsIndirectly h z

theorem IV63c (R : Deliberation M) (h x z : M.Thing)
    (target : R.goodTarget h x) (incidental : R.preventsBadAsSideEffect h x z) :
    R.wantsDirectly h x ∧ R.avoidsIndirectly h z :=
  let wants := R.b63cGoodIsDirectTarget h x target
  ⟨wants,R.b63cAvoidanceFollowsFromSamePursuit h x z wants incidental⟩

structure ComparativeChoice (M : EthicaPartI) where
  value : M.Thing → M.Operation → TimeReference → Int
  executable : M.Thing → M.Operation → TimeReference → Prop
  selectsOver : M.Thing → M.Operation → TimeReference → M.Operation → TimeReference → Prop
  b65GreaterValueDecidesInMatchedChoice : ∀ h p t q u,
    executable h p t → executable h q u → value h q u < value h p t → selectsOver h p t q u

theorem IV65 (D : ComparativeChoice M) (h : M.Thing) (p q : M.Operation)
    (t u : TimeReference) (pOK : D.executable h p t) (qOK : D.executable h q u)
    (ranks : D.value h q u < D.value h p t) : D.selectsOver h p t q u :=
  D.b65GreaterValueDecidesInMatchedChoice h p t q u pOK qOK ranks

theorem IV65c (D : ComparativeChoice M) (h : M.Thing) (cost gift : M.Operation)
    (here later : TimeReference) (doCost : D.executable h cost here) (takeGift : D.executable h gift later)
    (bundleDominates : D.value h gift later < D.value h cost here) :
    D.selectsOver h cost here gift later :=
  IV65 D h cost gift here later doCost takeGift bundleDominates

theorem IV66 (D : ComparativeChoice M) (h : M.Thing) (p q : M.Operation)
    (pFuture : D.executable h p .future) (qNow : D.executable h q .present)
    (matchedP : D.value h p .future = D.value h p .present)
    (underSameAspect : D.value h q .present < D.value h p .present) :
    D.selectsOver h p .future q .present :=
  IV65 D h p q .future .present pFuture qNow (matchedP.symm ▸ underSameAspect)

theorem IV66c (D : ComparativeChoice M) (h : M.Thing) (invest other : M.Operation)
    (investOK : D.executable h invest .present) (otherOK : D.executable h other .present)
    (presentCost futureGain foregone laterLoss : Int)
    (additionInvest : D.value h invest .present = futureGain - presentCost)
    (additionOther : D.value h other .present = foregone - laterLoss)
    (advantage : presentCost + foregone < futureGain + laterLoss) :
    D.selectsOver h invest .present other .present := by
  apply IV65c D h invest other .present .present investOK otherOK
  omega

theorem betterFutureOutcomeDoesNotOrderWholeAlternatives :
    ∃ futureGain immediateCost otherValue : Int, 0 < futureGain ∧ 0 < immediateCost ∧
      futureGain - immediateCost < otherValue :=
  ⟨2,4,0,by decide,by decide,by decide⟩

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}
variable {A : EthicaPartIII.Vocabulary T.val.val} {C : ConatusVocabulary A}
variable (U : AgencyBridges T.val.val A) (X : ActiveAffectBridges D U C)

include X in
theorem IV67 (R : Deliberation S.val.val) (h episode preserving risk : S.val.val.Thing)
    (t : S.val.val.Time) (fearOfDeath : D.HasKind .sadness h episode t)
    (deathAsRationalMotive : Prop) (asReason : deathAsRationalMotive → A.Acts h episode)
    (direct : R.goodTarget h preserving) (sideEffect : R.preventsBadAsSideEffect h preserving risk) :
    ¬ deathAsRationalMotive ∧ R.wantsDirectly h preserving ∧ R.avoidsIndirectly h risk :=
  ⟨IV63 S T U X h episode t fearOfDeath deathAsRationalMotive asReason,
    IV63c R h preserving risk direct sideEffect⟩
end Extended

end EthicaPartIV
#print axioms EthicaPartIV.IV62
#print axioms EthicaPartIV.Extended.IV63
#print axioms EthicaPartIV.IV63c
#print axioms EthicaPartIV.Extended.IV64
#print axioms EthicaPartIV.Extended.IV64c
#print axioms EthicaPartIV.IV65
#print axioms EthicaPartIV.IV65c
#print axioms EthicaPartIV.IV66
#print axioms EthicaPartIV.IV66c
#print axioms EthicaPartIV.Extended.IV67
