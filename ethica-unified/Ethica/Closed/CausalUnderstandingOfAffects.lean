import Ethica.PartV.Core
import Ethica.Closed.AffectOrderAndDetachment
import Ethica.Closed.ModalComparativePresence

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII

variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
variable {Degree : Type} [LT Degree] (T : AttributionOrder F Degree)
variable (I : ImaginedCausation F Degree T)
variable {Context : Type _} (V : TemporalImageCore F A) (J : ComparativeImageLaws F A V Context)
variable (W : EthicaPartIV.Vocabulary F.affect) (L : ModalComparisonLaws F A V J W)

structure ComparedCausalImages where
  imaginesSimply : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Time → Context → Prop
  awareOfADeterminingCause : F.M.Thing → F.M.Thing → F.M.Time → Context → Prop
  simpleWithoutKnownCauseIsImaginedFree :
    ∀ h e x i t a, imaginesSimply h e i t a → ¬ awareOfADeterminingCause h e t a →
      I.imaginedFree h e x t
  necessaryViewGivesDeterminedAttribution :
    ∀ h e x t n, L.imaginedNecessary h e t n → I.imaginedDetermined h e x t
  sameEpisodeComparisonTransfersToImage :
    ∀ h e x i t a n, imaginesSimply h e i t a → L.imaginedNecessary h e t n →
      J.otherwiseComparable h e i t a n →
      T.toward h e x t (I.determinedCharge h e x t) < T.toward h e x t (T.charge h e x t) →
      J.strongerAffect h i t a n
  possibleViewIsNonnecessary :
    ∀ h e t p, L.imaginedPossibleFuture h e t p → L.imaginedNonnecessary h e t p
  contingentViewIsNonnecessary :
    ∀ h e t c, L.imaginedContingent h e t c → L.imaginedNonnecessary h e t c

theorem V05 (C : ComparedCausalImages F A T I V J W L)
    (h b e x : F.M.Thing) (o : F.M.Operation) (i : F.M.Idea) (t : F.M.Time)
    (k : Direction) (a n p c : Context) (common : CommonImageComparison F A h b e o i t)
    (felt : F.Felt A E D h x t k) (directedValence : k = .joy ∨ k = .sadness)
    (simple : C.imaginesSimply h e i t a) (unaware : ¬ C.awareOfADeterminingCause h e t a)
    (necessary : L.imaginedNecessary h e t n)
    (possible : L.imaginedPossibleFuture h e t p) (contingent : L.imaginedContingent h e t c)
    (an : J.otherwiseComparable h e i t a n)
    (np : ComparablePair F A V J common n p) (nc : ComparablePair F A V J common n c) :
    (k = .joy ∨ k = .sadness) ∧ J.strongerAffect h i t a n ∧
      J.strongerAffect h i t a p ∧ J.strongerAffect h i t a c := by
  have f := C.simpleWithoutKnownCauseIsImaginedFree h e x i t a simple unaware
  have d := C.necessaryViewGivesDeterminedAttribution h e x t n necessary
  have top := C.sameEpisodeComparisonTransfersToImage h e x i t a n simple necessary an
    (F.III49 A E D T I h e x t k felt f d)
  have poss := F.IV11 A V J W L common n p np necessary (C.possibleViewIsNonnecessary h e t p possible)
  have cont := F.IV11 A V J W L common n c nc necessary (C.contingentViewIsNonnecessary h e t c contingent)
  exact ⟨directedValence,top,L.strictAffectComparisonComposes h i t a n p top poss,
    L.strictAffectComparisonComposes h i t a n c top cont⟩

structure TracingCausalNecessity where
  understandsDetermination : F.M.Thing → F.M.Thing → F.M.Time → Prop
  lessPassiveWithThatUnderstanding : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  revisedCharge : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Degree
  tracesTheCauseOfTheSameTarget :
    ∀ h e x t w (n : F.M.FiniteOperativeState w)
      (chain : Nat → F.M.FiniteOperativeState w),
      n.val.1 = e → chain 0 = n →
      (∀ j, F.M.FiniteOperativePredecessor w (chain (j+1)) (chain j)) →
      (∀ v, F.M.isCase v → F.M.sameDivineOrder w v →
        ∀ a, F.M.DeterminateIn w e a ↔ F.M.DeterminateIn v e a) →
      understandsDetermination h e t → revisedCharge h e x t < T.charge h e x t
  sameReattributionReducesPassiveDependence :
    ∀ h e x t, understandsDetermination h e t →
      revisedCharge h e x t < T.charge h e x t → lessPassiveWithThatUnderstanding h e x t

/-- I.28 and I.29 describe determination of the exact target;
the subject's understanding and change in charge require separate inputs. -/
theorem V06LowerChargeAtSameTarget (B : TracingCausalNecessity F T)
    (h e x : F.M.Thing) (t : F.M.Time)
    (w : F.M.Case) (hw : F.M.isCase w) (n : F.M.FiniteOperativeState w)
    (sameEndpoint : n.val.1 = e) (existsTarget : F.M.Exists e)
    (understood : B.understandsDetermination h e t) :
    B.revisedCharge h e x t < T.charge h e x t := by
  let S := F.C.toThroughII.I
  obtain ⟨chain,start,previous⟩ := EthicaPartI.Extended.I28 S w hw n
  obtain ⟨_,_,necessary⟩ := EthicaPartI.Extended.I29 S
  exact B.tracesTheCauseOfTheSameTarget h e x t w n chain sameEndpoint start previous
    (fun v hv order o => ((necessary e existsTarget w v hw hv order).2 o).1) understood

theorem V06 (B : TracingCausalNecessity F T)
    (h e x : F.M.Thing) (t : F.M.Time) (k : Direction)
    (w : F.M.Case) (hw : F.M.isCase w) (n : F.M.FiniteOperativeState w)
    (sameEndpoint : n.val.1 = e) (existsTarget : F.M.Exists e)
    (felt : F.Felt A E D h x t k) (understood : B.understandsDetermination h e t) :
    F.Felt A E D h x t k ∧
      T.toward h e x t (B.revisedCharge h e x t) < T.toward h e x t (T.charge h e x t) ∧
      B.lessPassiveWithThatUnderstanding h e x t := by
  have lower := F.V06LowerChargeAtSameTarget T B h e x t w hw n sameEndpoint existsTarget understood
  have direction := F.III48Partial A E D T h e x t k _ felt lower
  exact ⟨direction.1,direction.2,B.sameReattributionReducesPassiveDependence h e x t understood lower⟩

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII

variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (K : ThroughIIConstitution.CommonKnowledgeLayer F.C A)
  {W : EthicaPartIV.Vocabulary F.affect} (R : EthicaPartV.Vocabulary W)

structure UnreinforcedOpposition where
  originatesFromReason : F.M.Thing → F.M.Operation → Prop
  reasonsThroughCommonAspect : F.M.Thing → F.M.Operation → F.M.Thing → F.M.Idea → Prop
  isAffectTowardAbsent : F.M.Thing → F.M.Operation → F.M.Thing → F.M.Time → Prop
  notExternallySustained : F.M.Thing → F.M.Operation → F.M.Time → Prop
  rationalAffectTakesUpCommonConcept :
    ∀ h p a q, originatesFromReason h p → CommonInFamily F.N K.common F.N.Body a →
      K.recognition.isIdeaOfFeature q a → F.N.perceivesOccurrenceIdea h q →
      ∃ j, reasonsThroughCommonAspect h p a j ∧
        K.asCommon h a j ∧ F.N.perceivesOccurrenceIdea h j
  absentTargetPermitsRestraint :
    ∀ h q e t, isAffectTowardAbsent h q e t → A.imagination.blocksPresence h e t →
      notExternallySustained h q t
  rationalAspectStaysStableInThisContest :
    ∀ h p q a j t, reasonsThroughCommonAspect h p a j → F.N.AdequateIdea j →
      notExternallySustained h q t → ∀ u, R.later t u → ¬ R.changeIn h p t u

/-- Exclusion from present imagination is stronger than
external absence. II.17 applies to the same trace and subject. -/
theorem V07BlockedPresenceFromRepresentedTrace
    (h g b e : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (external : F.N.Body e)
    (trace : A.imagination.affectAt b e o t)
    (absent : ∀ i, F.N.occurrenceRepresentedBy i b o → ¬ A.imagination.presentsAsHere h e i t) :
    A.imagination.blocksPresence h e t := by
  apply Classical.byContradiction
  intro hb
  obtain ⟨i,rep,_,_,here⟩ := F.C.II17 A h g b e human actual hg own external o t trace hb
  exact absent i rep here

theorem V07 (B : UnreinforcedOpposition F A K R) (ax : R.Ax1)
    (L : InitialPhysicsLaws A.motion) (P : BodyMotionBridges A.motion)
    (h g b e : F.M.Thing) (o p q : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (external : F.N.Body e)
    (trace : A.imagination.affectAt b e o t)
    (absent : ∀ i, F.N.occurrenceRepresentedBy i b o → ¬ A.imagination.presentsAsHere h e i t)
    (towardAbsent : B.isAffectTowardAbsent h q e t)
    (rational : B.originatesFromReason h p)
    (hasP : R.takesPlace h p t) (hasQ : R.takesPlace h q t)
    (contrary : R.contraryIn h p q t) :
    A.imagination.blocksPresence h e t ∧
    ∃ u, R.later t u ∧ ¬ R.changeIn h p t u ∧
      R.changeIn h q t u ∧ ¬ R.contraryIn h p q u := by
  have blocked := F.V07BlockedPresenceFromRepresentedTrace A h g b e o t human actual hg own external trace absent
  have unsupported := B.absentTargetPermitsRestraint h q e t towardAbsent blocked
  obtain ⟨a,common,k⟩ := F.C.II38 A K L P g hg
  obtain ⟨s,idea,access,_⟩ := (k h human actual).1
  obtain ⟨j,known,asCommon,seen⟩ := B.rationalAffectTakesUpCommonConcept h p a s rational common idea access
  have stable := B.rationalAspectStaysStableInThisContest h p q a j t known
    ((k h human actual).2 j asCommon seen) unsupported
  obtain ⟨u,when,changes,ends⟩ := ax h p q t hasP hasQ contrary
  exact ⟨blocked,u,when,stable u when,changes.resolve_left (stable u when),ends⟩

structure ConcurrentAffectCauses where
  explainsAsJointCause : F.M.Thing → F.M.Operation → (F.M.Thing → Prop) → Prop
  jointPowerGrows : F.M.Operation → (F.M.Thing → Prop) → (F.M.Thing → Prop) → Prop
  strongerInSameRespect : F.M.Operation → F.M.Thing → F.M.Thing → Prop
  strictEffectiveAddition :
    ∀ e f o (S T : F.M.Thing → Prop) c,
      explainsAsJointCause e o S → explainsAsJointCause f o T →
      (∀ x, S x → T x) → T c → ¬ S c →
      (∀ x, T x → F.conatus.SameOperativeProfile x) → jointPowerGrows o S T
  increaseReachesThisAffect :
    ∀ e f o S T, explainsAsJointCause e o S → explainsAsJointCause f o T →
      jointPowerGrows o S T → strongerInSameRespect o f e

theorem V08 (B : ConcurrentAffectCauses F)
    (e f : F.M.Thing) (o : F.M.Operation) (S T : F.M.Thing → Prop) (c : F.M.Thing)
    (before : B.explainsAsJointCause e o S) (after : B.explainsAsJointCause f o T)
    (retains : ∀ x, S x → T x) (additional : T c) (new : ¬ S c)
    (finite : ∀ x, T x → F.M.FiniteDeterminate x) :
    B.jointPowerGrows o S T ∧ B.strongerInSameRespect o f e := by
  have power := B.strictEffectiveAddition e f o S T c before after retains additional new
    (fun x hx => (F.persistence.III07 x (finite x hx)).1)
  exact ⟨power,B.increaseReachesThisAffect e f o S T before after power⟩

/-- In the optional finite additive reading of V.8, a retained
list plus a fresh list has strictly greater weight exactly when
some fresh entry has positive weight. The algebra does not certify
that any entry is really a distinct effective cause. -/
theorem V08AdditiveNewCauseExactlyPositive {C : Type} (w : C → Nat) (old fresh : List C) :
    (old.map w).sum < ((old ++ fresh).map w).sum ↔
      ∃ c, c ∈ fresh ∧ 0 < w c := by
  have freshPositive : 0 < (fresh.map w).sum ↔ ∃ c, c ∈ fresh ∧ 0 < w c := by
    induction fresh with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons,List.sum_cons,List.mem_cons]
      constructor
      · intro pos
        by_cases on : 0 < w x
        · exact ⟨x,.inl rfl,on⟩
        · have more : 0 < (rest.map w).sum := by omega
          obtain ⟨c,mem,val⟩ := ih.mp more
          exact ⟨c,.inr mem,val⟩
      · rintro ⟨c,rfl | member,val⟩
        · omega
        · have more := ih.mpr ⟨c,member,val⟩
          omega
  have appendSum (l r : List Nat) : (l ++ r).sum = l.sum + r.sum := by
    induction l with
    | nil => simp
    | cons x rest ih => simp [List.sum_cons, ih, Nat.add_assoc]
  rw [List.map_append,appendSum]
  constructor
  · intro inc
    exact freshPositive.mp (by omega)
  · intro ex
    have more := freshPositive.mpr ex
    omega

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  {Degree : Type} [LT Degree] (T : AttributionOrder F Degree)

structure DistributedAffectiveAttention where
  sameTotalAffect : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  moreCausesConsideredTogether : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  restrictsThoughtLess : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  lessHarmful : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  makesLessPassive : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  comparableExternalCause : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  broadCharge : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Degree
  broadAttentionIsLessRestrictive :
    ∀ h b n t, sameTotalAffect h b n t → moreCausesConsideredTogether h b n t →
      restrictsThoughtLess h b n t
  lesserRestrictionIsLessHarmInThisRespect :
    ∀ h b n t, restrictsThoughtLess h b n t → lessHarmful h b n t
  lesserRestrictionLessensPassiveDependence :
    ∀ h b n t, F.conatus.SameOperativeProfile h → restrictsThoughtLess h b n t →
      makesLessPassive h b n t
  narrowsEachComparableAttribution :
    ∀ h e b n t, sameTotalAffect h b n t → moreCausesConsideredTogether h b n t →
      comparableExternalCause h e b n t → broadCharge h e b t < T.charge h e b t
  matchedNarrowAttributionPreservesComparison :
    ∀ h e b n t, comparableExternalCause h e b n t →
      T.toward h e b t (T.charge h e b t) = T.toward h e n t (T.charge h e n t)

theorem V09 (B : DistributedAffectiveAttention F T) (h b n : F.M.Thing)
    (t : F.M.Time) (k : Direction) (finite : F.M.FiniteDeterminate h)
    (felt : F.Felt A E D h b t k)
    (equal : B.sameTotalAffect h b n t) (breadth : B.moreCausesConsideredTogether h b n t) :
    B.lessHarmful h b n t ∧ B.makesLessPassive h b n t ∧
      ∀ e, B.comparableExternalCause h e b n t →
        T.toward h e b t (B.broadCharge h e b t) < T.toward h e n t (T.charge h e n t) := by
  have scope := B.broadAttentionIsLessRestrictive h b n t equal breadth
  refine ⟨B.lesserRestrictionIsLessHarmInThisRespect h b n t scope,
    B.lesserRestrictionLessensPassiveDependence h b n t (F.persistence.III07 h finite).1 scope,?_⟩
  intro e matching
  have lower := B.narrowsEachComparableAttribution h e b n t equal breadth matching
  have same := (F.III48Partial A E D T h e b t k (B.broadCharge h e b t) felt lower).2
  simpa only [B.matchedNarrowAttributionPreservesComparison h e b n t matching] using same


/-- V.9 can compare two configurations of attention within one felt
    episode. Causal weights here are attributions and need not be the
    strength of the causes discussed in V.8. -/
structure AttentionWithinAffect (Context : Type _) where
  total : F.M.Thing → F.M.Thing → F.M.Time → Context → Degree
  chargeIn : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Context → Degree
  considers : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Context → Prop
  restrictsLess : F.M.Thing → F.M.Thing → F.M.Time → Context → Context → Prop
  harmsLess : F.M.Thing → F.M.Thing → F.M.Time → Context → Context → Prop
  isLessPassive : F.M.Thing → F.M.Thing → F.M.Time → Context → Context → Prop
  newAttentionAtSameTotalRelaxesRestriction :
    ∀ h x t broad narrow e,
      total h x t broad = total h x t narrow →
      (∀ c, considers h x c t narrow → considers h x c t broad) →
      considers h x e t broad → ¬ considers h x e t narrow →
      restrictsLess h x t broad narrow
  relaxedRestrictionLessensHarm :
    ∀ h x t broad narrow, restrictsLess h x t broad narrow → harmsLess h x t broad narrow
  relaxedRestrictionLessensPassivity :
    ∀ h x t broad narrow, F.conatus.SameOperativeProfile h →
      restrictsLess h x t broad narrow → isLessPassive h x t broad narrow

theorem V09WithinOneAffect {Context : Type _} (B : AttentionWithinAffect (Degree := Degree) F Context)
    (h x e added : F.M.Thing) (t : F.M.Time) (k : Direction) (broad narrow : Context)
    (finite : F.M.FiniteDeterminate h) (felt : F.Felt A E D h x t k)
    (equal : B.total h x t broad = B.total h x t narrow)
    (retained : ∀ c, B.considers h x c t narrow → B.considers h x c t broad)
    (present : B.considers h x added t broad) (fresh : ¬ B.considers h x added t narrow)
    (fixedCause : B.considers h x e t narrow)
    (baseline : B.chargeIn h x e t narrow = T.charge h e x t)
    (less : B.chargeIn h x e t broad < B.chargeIn h x e t narrow) :
    F.Felt A E D h x t k ∧ B.harmsLess h x t broad narrow ∧ B.isLessPassive h x t broad narrow ∧
      B.considers h x e t narrow ∧ B.considers h x e t broad ∧ T.toward h e x t (B.chargeIn h x e t broad) < T.toward h e x t (B.chargeIn h x e t narrow) := by
  have frees := B.newAttentionAtSameTotalRelaxesRestriction h x t broad narrow added equal retained present fresh
  rw [baseline] at less ⊢
  have scope := F.III48Partial A E D T h e x t k _ felt less
  exact ⟨scope.1,B.relaxedRestrictionLessensHarm h x t broad narrow frees,
    B.relaxedRestrictionLessensPassivity h x t broad narrow (F.persistence.III07 h finite).1 frees,
    fixedCause,retained e fixedCause,scope.2⟩

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII EthicaPartIII
variable (F : ThroughIIConstitution) (L : ThroughII.LocalAffectParallelism F.toThroughII)
  (D : DerivationBridges F.N)

structure RationalOrderingOfAffections where
  contraryAffectsObstructAt : F.M.Thing → F.M.Time → Prop
  canUsePriorAdequateIdeasAt : F.M.Thing → F.M.Time → Prop
  nominatedBasisAt : F.M.Thing → F.M.Time → List F.M.Idea → Prop
  freeToUseReasonWithoutThisObstacle :
    ∀ h t ps, ¬ contraryAffectsObstructAt h t → canUsePriorAdequateIdeasAt h t →
      nominatedBasisAt h t ps → ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p
  realizingThisDerivationGivesMentalOrder :
    ∀ h i j ps t, i ∈ ps → D.followsInMind ps j h →
      F.N.perceivesOccurrenceIdea h j → F.N.AdequateIdea j → canUsePriorAdequateIdeasAt h t →
      L.thoughtOrderHere h i j

/-- The nominated prior ideas yield a mental order with the
specified premise and conclusion. The bodily side needs V.1
and its independent matching hypotheses. -/
theorem V10AdequateDerivationWithNamedMentalOrder (B : RationalOrderingOfAffections F L D)
    (h : F.M.Thing) (i j : F.M.Idea) (t : F.M.Time) (ps : List F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (clear : ¬ B.contraryAffectsObstructAt h t) (available : B.canUsePriorAdequateIdeasAt h t)
    (basis : B.nominatedBasisAt h t ps)
    (uses : i ∈ ps) (derives : D.followsInMind ps j h) :
    F.N.AdequateIdea j ∧ L.thoughtOrderHere h i j := by
  have premise := B.freeToUseReasonWithoutThisObstacle h t ps clear available basis
  have info := F.II40 D h ps j human actual derives premise
  have mental := B.realizingThisDerivationGivesMentalOrder h i j ps t uses derives info.1 info.2 available
  exact ⟨info.2,mental⟩

theorem V10 (B : RationalOrderingOfAffections F L D)
    (R : AttrDeterminationBridges F.N)
    (h b x y : F.M.Thing) (i j : F.M.Idea) (o : F.M.Operation) (t : F.M.Time)
    (ps : List F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (clear : ¬ B.contraryAffectsObstructAt h t) (available : B.canUsePriorAdequateIdeasAt h t)
    (basis : B.nominatedBasisAt h t ps)
    (uses : i ∈ ps) (derives : D.followsInMind ps j h)
    (own : F.N.directMindObject h b)
    (whereX : L.belongsToBody b x) (whereY : L.belongsToBody b y)
    (mindI : L.contemplatedBy h i) (mindJ : L.contemplatedBy h j)
    (ri : F.M.ideatum i = .existence x) (rj : F.M.ideatum j = .existence y)
    (body : F.N.Body b) (ab : F.M.Exists b) (ai : F.M.Exists (F.N.ideaMode i)) :
    F.N.AdequateIdea j ∧ L.bodilyOrderHere b x y ∧ ¬ R.thinkingDeterminesBody i b o := by
  obtain ⟨adequate,mental⟩ := F.V10AdequateDerivationWithNamedMentalOrder L D B h i j t ps
    human actual clear available basis uses derives
  have parallel := F.toThroughII.V01 L R h b x y i j o own whereX whereY mindI mindJ ri rj body ab ai
  exact ⟨adequate,parallel.2.1.mp mental,parallel.2.2.2⟩

end EthicaClosed.ThroughIIConstitution

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII EthicaPartIII
variable (F : ThroughIIConstitution) (A : AffectionLayer F)

def RecallWindow (h d : F.M.Thing) (window : F.M.Time → Prop) (ts : List F.M.Time) : Prop :=
  ts.Nodup ∧ ∀ t ∈ ts, window t ∧ A.imagination.remembersAt h d t

/-- Recalling again at a date already recorded cannot extend this
    distinct-date window, independently of how many cues returned. -/
theorem V13RepeatedDateDoesNotExtend (h d : F.M.Thing)
    (window : F.M.Time → Prop) (ts : List F.M.Time) (t : F.M.Time)
    (already : t ∈ ts) : ¬ RecallWindow F A h d window (t :: ts) :=
  fun extended => (List.nodup_cons.mp extended.1).1 already

theorem recallAtDistinctTime (rules : AssociationBridges A.humanBody A.imagination)
    (h g b c d : F.M.Thing) (window : F.M.Time → Prop) (ts : List F.M.Time) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (god : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body d) (different : d ≠ c)
    (history : RecallWindow F A h d window ts) (inside : window t) (fresh : t ∉ ts)
    (associated : LearnedTogether A.humanBody A.imagination b c d)
    (returned : A.imagination.returnedFromTrace b c t)
    (unblocked : ¬ A.imagination.blocksPresence h d t) :
    RecallWindow F A h d window (t :: ts) ∧ ts.length < (t :: ts).length := by
  have recall := F.II18 A rules h g b c human actual god own t returned d body different associated unblocked
  refine ⟨⟨List.nodup_cons.mpr ⟨fresh,history.1⟩,?_⟩, by simp⟩
  intro u membership
  rcases List.mem_cons.mp membership with eq | earlier
  · subst u
    exact ⟨inside,recall⟩
  · exact history.2 u earlier

theorem V13 (rules : AssociationBridges A.humanBody A.imagination)
    (h g b c d : F.M.Thing) (window : F.M.Time → Prop) (ts : List F.M.Time) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (god : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body d) (different : d ≠ c)
    (history : RecallWindow F A h d window ts) (inside : window t) (fresh : t ∉ ts)
    (associated : LearnedTogether A.humanBody A.imagination b c d)
    (returned : A.imagination.returnedFromTrace b c t)
    (unblocked : ¬ A.imagination.blocksPresence h d t) :
    RecallWindow F A h d window (t :: ts) ∧ ts.length < (t :: ts).length :=
  F.recallAtDistinctTime A rules h g b c d window ts t human actual god own body different
    history inside fresh associated returned unblocked

end EthicaClosed.ThroughIIConstitution

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (B : ConcurrentAffectCauses F)

structure AffectiveEngagement where
  sameImageAtAffect : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  occupiesMindMore : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  observedRecurrenceAndPowerIncreaseEngagement :
    ∀ h d e f o (window : F.M.Time → Prop) (old fresh : List F.M.Time),
      sameImageAtAffect h d e → sameImageAtAffect h d f →
      F.C.RecallWindow A h d window old → F.C.RecallWindow A h d window fresh →
      old.length < fresh.length → B.strongerInSameRespect o f e → occupiesMindMore h f e

theorem V11 (G : AffectiveEngagement F A B) (rules : AssociationBridges A.humanBody A.imagination)
    (h g b c d e f : F.M.Thing) (o : F.M.Operation)
    (window : F.M.Time → Prop) (ts : List F.M.Time) (t : F.M.Time)
    (S T : F.M.Thing → Prop)
    (human : F.N.human h) (actual : F.M.Exists h) (god : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body d) (different : d ≠ c)
    (history : F.C.RecallWindow A h d window ts) (inside : window t) (fresh : t ∉ ts)
    (associated : LearnedTogether A.humanBody A.imagination b c d)
    (returned : A.imagination.returnedFromTrace b c t)
    (unblocked : ¬ A.imagination.blocksPresence h d t)
    (firstImage : G.sameImageAtAffect h d e) (secondImage : G.sameImageAtAffect h d f)
    (before : B.explainsAsJointCause e o S) (after : B.explainsAsJointCause f o T)
    (retains : ∀ x, S x → T x) (additional : T c) (new : ¬ S c)
    (finite : ∀ x, T x → F.M.FiniteDeterminate x) :
    F.C.RecallWindow A h d window (t :: ts) ∧ ts.length < (t :: ts).length ∧
      B.strongerInSameRespect o f e ∧ G.occupiesMindMore h f e := by
  obtain ⟨recalled,more⟩ := F.C.recallAtDistinctTime A rules h g b c d window ts t human actual god own body
    different history inside fresh associated returned unblocked
  have force := (F.V08 B e f o S T c before after retains additional new finite).2
  exact ⟨recalled,more,force,G.observedRecurrenceAndPowerIncreaseEngagement
    h d e f o window ts (t :: ts) firstImage secondImage history recalled more force⟩

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII EthicaPartIII
variable (F : ThroughIIConstitution) (A : AffectionLayer F) (D : DerivationBridges F.N)

structure BindingOpportunities where
  jointlyContemplates : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  clarityConcernsSameCue : F.M.Thing → F.M.Idea → F.M.Thing → Prop
  adequateCueCanCoincideWithTarget :
    ∀ h x cue j t, clarityConcernsSameCue h j cue → F.N.perceivesOccurrenceIdea h j →
      F.N.AdequateIdea j → A.imagination.remembersAt h cue t →
      ∃ u, jointlyContemplates h x cue u
  jointAttentionRealizesBodilyAssociation :
    ∀ h b x cue u, F.N.directMindObject h b → jointlyContemplates h x cue u →
      LearnedTogether A.humanBody A.imagination b cue x

/-- Actual recollection plus clarity of the same cue gives a
new association only through the joint-attention bridges. -/
theorem V12BindingFromRecalledAdequateCue (B : BindingOpportunities F A)
    (h b cue x : F.M.Thing) (j : F.M.Idea) (t : F.M.Time)
    (own : F.N.directMindObject h b)
    (sameCue : B.clarityConcernsSameCue h j cue)
    (seen : F.N.perceivesOccurrenceIdea h j) (adequate : F.N.AdequateIdea j)
    (recollect : A.imagination.remembersAt h cue t) :
    ∃ u, B.jointlyContemplates h x cue u ∧ LearnedTogether A.humanBody A.imagination b cue x := by
  obtain ⟨u,joint⟩ := B.adequateCueCanCoincideWithTarget h x cue j t sameCue seen adequate recollect
  exact ⟨u,joint,B.jointAttentionRealizesBodilyAssociation h b x cue u own joint⟩

theorem V12 (B : BindingOpportunities F A)
    (rules : AssociationBridges A.humanBody A.imagination)
    (h g b c cue x ordinary : F.M.Thing) (j : F.M.Idea) (ps : List F.M.Idea)
    (window : F.M.Time → Prop) (ts : List F.M.Time) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (god : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body cue) (different : cue ≠ c)
    (derives : D.followsInMind ps j h)
    (premises : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p)
    (sameCue : B.clarityConcernsSameCue h j cue)
    (history : RecallWindow F A h cue window ts) (inside : window t) (fresh : t ∉ ts)
    (associated : LearnedTogether A.humanBody A.imagination b c cue)
    (returned : A.imagination.returnedFromTrace b c t)
    (unblocked : ¬ A.imagination.blocksPresence h cue t)
    (matchedOrdinaryLacksOpportunity : ∀ u, B.jointlyContemplates h x cue u →
      ¬ B.jointlyContemplates h x ordinary u) :
    LearnedTogether A.humanBody A.imagination b cue x ∧
      ∃ u, B.jointlyContemplates h x cue u ∧ ¬ B.jointlyContemplates h x ordinary u := by
  obtain ⟨seen,adequate⟩ := F.II40 D h ps j human actual derives premises
  have historyPlus := (F.recallAtDistinctTime A rules h g b c cue window ts t human actual god own body different
    history inside fresh associated returned unblocked).1
  have recollect := (historyPlus.2 t (by simp)).2
  obtain ⟨u,joint,learned⟩ := F.V12BindingFromRecalledAdequateCue A B h b cue x j t
    own sameCue seen adequate recollect
  exact ⟨learned,u,joint,matchedOrdinaryLacksOpportunity u joint⟩

end EthicaClosed.ThroughIIConstitution

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII EthicaPartIII
variable (F : ThroughIIConstitution) (A : AffectionLayer F)
  (K : CommonKnowledgeLayer F A) (D : CommonAspectOfModification F A K)

structure ReferringAffectionsToGod where
  refersToGodByIdea : F.M.Thing → F.M.Operation → F.M.Idea → F.M.Thing → Prop
  actualTermOfThisAffection : F.M.Thing → F.M.Operation → F.M.Thing → Prop
  conceptLinksThisAffectionToGod :
    ∀ h b o e g a q, actualTermOfThisAffection b o e → F.M.God g →
      F.M.ConceivedThroughGod g e → D.conceptOfThatModificationThrough q b o a →
      F.N.perceivesOccurrenceIdea h q → F.N.AdequateIdea q → refersToGodByIdea h o q g

/-- I.15 and V.4 give dependence and an adequate common aspect
    before any premise about actual intentional reference is used. -/
theorem V14AdequateAspectAndDependence
    (L : InitialPhysicsLaws A.motion) (P : BodyMotionBridges A.motion)
    (h b : F.M.Thing) (j : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (body : F.N.Body b) (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence b) (finite : F.M.FiniteDeterminate b) :
    ∃ g, F.M.God g ∧
      ∀ o e, F.N.objectOccurrence b o → F.M.Exists e →
        ∃ a q, D.conceptOfThatModificationThrough q b o a ∧ F.N.perceivesOccurrenceIdea h q ∧
          F.N.AdequateIdea q ∧ F.M.ConceivedThroughGod g e := by
  obtain ⟨g,hg,_,each,_⟩ := EthicaPartI.Extended.I15 F.toThroughII.I
  refine ⟨g,hg,?_⟩
  intro o e occurs existsE
  obtain ⟨a,q,_,aspect,seen,adequate⟩ :=
    F.V04 A K D L P g h b j o hg human actual body own primary tag finite occurs
  exact ⟨a,q,aspect,seen,adequate,(each e existsE).2⟩

theorem V14 (G : ReferringAffectionsToGod F A K D)
    (L : InitialPhysicsLaws A.motion) (P : BodyMotionBridges A.motion)
    (h b : F.M.Thing) (j : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (body : F.N.Body b) (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence b) (finite : F.M.FiniteDeterminate b) :
    ∃ g, F.M.God g ∧
      ∀ o e, F.N.objectOccurrence b o → G.actualTermOfThisAffection b o e → F.M.Exists e →
        ∃ a q, D.conceptOfThatModificationThrough q b o a ∧ F.N.perceivesOccurrenceIdea h q ∧
          F.N.AdequateIdea q ∧ G.refersToGodByIdea h o q g := by
  obtain ⟨g,hg,each⟩ :=
    F.V14AdequateAspectAndDependence A K D L P h b j human actual body own primary tag finite
  refine ⟨g,hg,?_⟩
  intro o e occurs term existsE
  obtain ⟨a,q,aspect,seen,adequate,via⟩ := each o e occurs existsE
  exact ⟨a,q,aspect,seen,adequate,G.conceptLinksThisAffectionToGod h b o e g a q term hg
    via aspect seen adequate⟩


/-- For a chosen actual modification, separate the adequate common
    aspect from conceiving its finite contributor through God.
    An intentional reference of that particular affection is a
    further premise in the broader V.14 route above. -/
theorem V14AtRecognizedChange (h b e a : F.M.Thing) (o : F.M.Operation)
    (human : F.N.human h) (actual : F.M.Exists h) (existsE : F.M.Exists e)
    (own : F.N.directMindObject h b) (inside : F.N.Body b) (outside : F.N.Body e)
    (shared : CommonInFamily F.N K.common F.N.Body a)
    (joint : A.motion.jointlyDeterminesEffect b e o)
    (through : K.recognition.actsThroughFeature b e o a) :
    ∃ g i q, F.M.God g ∧ F.M.ConceivedThroughGod g e ∧
      F.N.occurrenceRepresentedBy i b o ∧ F.N.perceivesOccurrenceIdea h i ∧
      K.recognition.isIdeaOfFeature q a ∧ F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q := by
  obtain ⟨g,hg,_,each,_⟩ := EthicaPartI.Extended.I15 F.toThroughII.I
  obtain ⟨i,q,scope⟩ := F.V04AtRecognizedChange A K g h b e a o hg human actual own inside outside
    shared joint through
  exact ⟨g,i,q,hg,(each e existsE).2,scope⟩

end EthicaClosed.ThroughIIConstitution

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (K : ThroughIIConstitution.CommonKnowledgeLayer F.C A)
  (C : ThroughIIConstitution.CommonAspectOfModification F.C A K)
  (H : ThroughIIConstitution.ReferringAffectionsToGod F.C A K C)
  (M : ThroughIIConstitution.ReflectionLayer F.C)
  (B : MetaperceptionBridges F.N M.links)
  (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
  (G : ContemplationOfPower F A E D S)

structure DivineAttributionOfSelfUnderstanding where
  loveStronger : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  godIsTheConceivedCauseOfThisJoy :
    ∀ h o x q g t, G.fromContemplation h o x t → F.Felt A E D h x t .joy →
      H.refersToGodByIdea h o q g → F.N.AdequateIdea q → E.attributesExternally h g x t
  strongerJoyWithSameCauseMakesStrongerLove :
    ∀ h g x y t, G.strongerJoy y x → F.DirectedEpisode A E D h g x t .joy →
      F.DirectedEpisode A E D h g y t .joy → loveStronger h g y x t

theorem V15LoveFromSelfJoy (J : DivineAttributionOfSelfUnderstanding F A E D K C H S G)
    (h x g : F.M.Thing) (o : F.M.Operation) (q : F.M.Idea) (t : F.M.Time)
    (fromSelf : G.fromContemplation h o x t) (joy : F.Felt A E D h x t .joy)
    (ref : H.refersToGodByIdea h o q g) (adequate : F.N.AdequateIdea q) :
    F.DirectedEpisode A E D h g x t .joy :=
  ⟨joy,J.godIsTheConceivedCauseOfThisJoy h o x q g t fromSelf joy ref adequate⟩

include M B in
theorem V15AcrossContributors (J : DivineAttributionOfSelfUnderstanding F A E D K C H S G)
    (L : InitialPhysicsLaws A.motion) (P : BodyMotionBridges A.motion)
    (h b e d : F.M.Thing) (j : F.M.Idea) (o p : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h)
    (body : F.N.Body b) (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence b) (finite : F.M.FiniteDeterminate b)
    (existsE : F.M.Exists e) (existsD : F.M.Exists d)
    (attentionO : G.attendsToOwnPower h o t) (attentionP : G.attendsToOwnPower h p t)
    (jointO : A.motion.jointlyDeterminesEffect b e o) (occO : F.N.objectOccurrence b o)
    (jointP : A.motion.jointlyDeterminesEffect b d p) (occP : F.N.objectOccurrence b p)
    (termO : H.actualTermOfThisAffection b o e) (termP : H.actualTermOfThisAffection b p d)
    (more : G.clearer p o) :
    ∃ g x y, F.M.God g ∧ F.DirectedEpisode A E D h g x t .joy ∧
      F.DirectedEpisode A E D h g y t .joy ∧ J.loveStronger h g y x t := by
  obtain ⟨g,hg,each⟩ :=
    F.C.V14 A K C H L P h b j human actual body own primary tag finite
  obtain ⟨_,q,_,_,adeqQ,refQ⟩ := each o e occO termO existsE
  obtain ⟨_,r,_,_,adeqR,refR⟩ := each p d occP termP existsD
  obtain ⟨x,y,fromO,fromP,joyO,joyP,strong⟩ := F.III53AcrossContributors A E D M B S G h g b e d o p t
    human actual hg own attentionO attentionP jointO occO jointP occP more
  have loveO : F.DirectedEpisode A E D h g x t .joy :=
    F.V15LoveFromSelfJoy A E D K C H S G J h x g o q t fromO joyO refQ adeqQ
  have loveP : F.DirectedEpisode A E D h g y t .joy :=
    F.V15LoveFromSelfJoy A E D K C H S G J h y g p r t fromP joyP refR adeqR
  exact ⟨g,x,y,hg,loveO,loveP,J.strongerJoyWithSameCauseMakesStrongerLove h g x y t strong loveO loveP⟩

include M B in
theorem V15 (J : DivineAttributionOfSelfUnderstanding F A E D K C H S G)
    (L : InitialPhysicsLaws A.motion) (P : BodyMotionBridges A.motion)
    (h b e : F.M.Thing) (j : F.M.Idea) (o p : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h)
    (body : F.N.Body b) (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence b) (finite : F.M.FiniteDeterminate b)
    (existsE : F.M.Exists e)
    (attentionO : G.attendsToOwnPower h o t) (attentionP : G.attendsToOwnPower h p t)
    (jointO : A.motion.jointlyDeterminesEffect b e o) (occO : F.N.objectOccurrence b o)
    (jointP : A.motion.jointlyDeterminesEffect b e p) (occP : F.N.objectOccurrence b p)
    (termO : H.actualTermOfThisAffection b o e) (termP : H.actualTermOfThisAffection b p e)
    (more : G.clearer p o) :
    ∃ g x y, F.M.God g ∧ F.DirectedEpisode A E D h g x t .joy ∧
      F.DirectedEpisode A E D h g y t .joy ∧ J.loveStronger h g y x t :=
  F.V15AcrossContributors A E D K C H M B S G J L P h b e e j o p t
    human actual body own primary tag finite existsE existsE
    attentionO attentionP jointO occO jointP occP termO termP more

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed.FiniteOccasionAudit

def sumOn {Time : Type} (window : List Time) (weight : Time → Nat) : Nat :=
  (window.map weight).sum

theorem sumOn_mono {Time : Type} (window : List Time) (x y : Time → Nat)
    (le : ∀ t ∈ window, x t ≤ y t) : sumOn window x ≤ sumOn window y := by
  induction window with
  | nil => simp [sumOn]
  | cons t ts ih =>
    have hd := le t List.mem_cons_self
    have tl := ih (fun u mem => le u (List.mem_cons_of_mem t mem))
    simpa [sumOn] using Nat.add_le_add hd tl

structure OccasionProfile (Time : Type) where
  occurs : Time → Bool
  contribution : Time → Nat

def OccasionProfile.count {Time : Type} (P : OccasionProfile Time) (w : List Time) : Nat :=
  sumOn w (fun t => if P.occurs t then 1 else 0)

def OccasionProfile.force {Time : Type} (P : OccasionProfile Time) (w : List Time) : Nat :=
  sumOn w (fun t => if P.occurs t then P.contribution t else 0)

theorem finiteRivalDominance {Time Rival : Type} (window : List Time) (unique : window.Nodup)
    (love : OccasionProfile Time) (rival : Rival → OccasionProfile Time)
    (eligible : Rival → Prop)
    (covers : ∀ r, eligible r → ∀ t ∈ window, (rival r).occurs t = true → love.occurs t = true)
    (weightBound : ∀ r, eligible r → ∀ t ∈ window, (rival r).occurs t = true →
      (rival r).contribution t ≤ love.contribution t) :
    window.Nodup ∧ ∀ r, eligible r →
      (rival r).count window ≤ love.count window ∧ (rival r).force window ≤ love.force window := by
  refine ⟨unique,fun r admitted => ⟨sumOn_mono window _ _ ?_, sumOn_mono window _ _ ?_⟩⟩
  · intro t ht
    cases hr : (rival r).occurs t with
    | false => simp [hr]
    | true => simp [hr,covers r admitted t ht hr]
  · intro t ht
    cases hr : (rival r).occurs t with
    | false => simp [hr]
    | true => simpa [hr,covers r admitted t ht hr] using weightBound r admitted t ht hr

theorem moreOccasionsNeedNotMeanMoreForce :
    ∃ a b : OccasionProfile Bool,
      a.count [false,true] < b.count [false,true] ∧ b.force [false,true] < a.force [false,true] :=
  ⟨⟨id,fun _ => 3⟩,⟨fun _ => true,fun _ => 1⟩,by decide,by decide⟩

end EthicaClosed.FiniteOccasionAudit

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII FiniteOccasionAudit
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (K : ThroughIIConstitution.CommonKnowledgeLayer F.C A)
  (C : ThroughIIConstitution.CommonAspectOfModification F.C A K)
  (H : ThroughIIConstitution.ReferringAffectionsToGod F.C A K C)
  (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
  (G : ContemplationOfPower F A E D S)

structure OccupationWithinWindow (h g b : F.M.Thing) (w : List F.M.Time) where
  love : OccasionProfile F.M.Time
  rival : F.M.Thing → OccasionProfile F.M.Time
  eligible : F.M.Thing → Prop
  occupiesAtLeast : F.M.Thing → Prop
  eachRivalOccasionHasRelevantSelfJoy :
    ∀ r, eligible r → ∀ t ∈ w, (rival r).occurs t = true →
      ∃ o e x, F.N.objectOccurrence b o ∧ H.actualTermOfThisAffection b o e ∧ F.M.Exists e ∧
        G.fromContemplation h o x t ∧ F.Felt A E D h x t .joy
  recognizedJoySustainsThisSameLove :
    ∀ r t x, eligible r → t ∈ w → (rival r).occurs t = true →
      F.DirectedEpisode A E D h g x t .joy → love.occurs t = true
  contributionNoSmallerAtMatchedOccasions :
    ∀ r, eligible r → ∀ t ∈ w, (rival r).occurs t = true → love.occurs t = true →
      (rival r).contribution t ≤ love.contribution t
  occupationOrderRespectsBothComparisons :
    ∀ r, eligible r → (rival r).count w ≤ love.count w →
      (rival r).force w ≤ love.force w → occupiesAtLeast r

/-- The V.14–V.15 route supplies matched occasions, before any
    comparison of their contributions or of mental occupation. -/
theorem V16OccasionCoverage (J : DivineAttributionOfSelfUnderstanding F A E D K C H S G)
    (L : InitialPhysicsLaws A.motion) (P : BodyMotionBridges A.motion)
    (h b : F.M.Thing) (j : F.M.Idea) (w : List F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h)
    (body : F.N.Body b) (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence b) (finite : F.M.FiniteDeterminate b) :
    ∃ g, F.M.God g ∧ ∀ Q : OccupationWithinWindow F A E D K C H S G h g b w,
      ∀ r, Q.eligible r → ∀ t ∈ w, (Q.rival r).occurs t = true → Q.love.occurs t = true := by
  obtain ⟨g,hg,each⟩ := F.C.V14 A K C H L P h b j human actual body own primary tag finite
  refine ⟨g,hg,?_⟩
  intro Q
  intro r eligible t inside active
  obtain ⟨o,e,x,occ,term,existent,contemplates,joy⟩ :=
    Q.eachRivalOccasionHasRelevantSelfJoy r eligible t inside active
  obtain ⟨_,q,_,_,adequate,rel⟩ := each o e occ term existent
  exact Q.recognizedJoySustainsThisSameLove r t x eligible inside active
    (F.V15LoveFromSelfJoy A E D K C H S G J h x g o q t contemplates joy rel adequate)

theorem V16 (J : DivineAttributionOfSelfUnderstanding F A E D K C H S G)
    (L : InitialPhysicsLaws A.motion) (P : BodyMotionBridges A.motion)
    (h b : F.M.Thing) (j : F.M.Idea) (w : List F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h)
    (body : F.N.Body b) (own : F.N.directMindObject h b) (primary : F.N.primaryIdeaFor j h)
    (tag : F.M.ideatum j = .existence b) (finite : F.M.FiniteDeterminate b) (noDup : w.Nodup) :
    ∃ g, F.M.God g ∧ ∀ Q : OccupationWithinWindow F A E D K C H S G h g b w,
      ∀ r, Q.eligible r → (Q.rival r).count w ≤ Q.love.count w ∧
        (Q.rival r).force w ≤ Q.love.force w ∧ Q.occupiesAtLeast r := by
  obtain ⟨g,hg,each⟩ :=
    F.V16OccasionCoverage A E D K C H S G J L P h b j w human actual body own primary tag finite
  refine ⟨g,hg,?_⟩
  intro Q
  have cover := each Q
  have comparison := (finiteRivalDominance w noDup Q.love Q.rival Q.eligible cover
    (fun r eligible t inside active => Q.contributionNoSmallerAtMatchedOccasions r eligible t inside active
      (cover r eligible t inside active))).2
  intro r eligible
  obtain ⟨count,force⟩ := comparison r eligible
  exact ⟨count,force,Q.occupationOrderRespectsBothComparisons r eligible count force⟩

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed

/-- I.20c2 excludes a change of expression of any of God's
    attributes between two admissible cases. -/
theorem V17NoDivineExpressionChange (I : EthicaPartI.ExtendedModel)
    (g : I.val.val.Thing) (hg : I.val.val.God g) :
    ¬ ∃ w v a, I.val.val.isCase w ∧ I.val.val.isCase v ∧ I.val.val.AttributeOf a g ∧
      I.val.val.attributeExpressedInCase w a g ∧ ¬ I.val.val.attributeExpressedInCase v a g := by
  rintro ⟨w,v,a,hw,hv,attr,there,absent⟩
  exact absent (((EthicaPartI.Extended.I20c2 I g hg w v hw hv).2 a attr).mp there)

end EthicaClosed

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (R : TruthBridges F.N)

structure DivinePassivityScope where
  passionNeedsInadequacyInThisDivineScope :
    ∀ g e, F.M.God g → F.affect.Suffers g e →
      ∃ i, R.referredToGodAsComplete i ∧ ¬ F.N.AdequateIdea i
  truthIsAdequacyInCompleteDivineScope :
    ∀ i, R.referredToGodAsComplete i → F.M.isTrueIdea i → F.N.AdequateIdea i
  transitionRequiresChangeInDivineExpression :
    ∀ g e t, F.M.God g → (F.Felt A E D g e t .joy ∨ F.Felt A E D g e t .sadness) →
      ∃ w v a, F.M.isCase w ∧ F.M.isCase v ∧ F.M.AttributeOf a g ∧
        F.M.attributeExpressedInCase w a g ∧ ¬ F.M.attributeExpressedInCase v a g

theorem V17 (J : DivinePassivityScope F A E D R) (g : F.M.Thing)
    (hg : F.M.God g) :
    (∀ e, ¬ F.affect.Suffers g e) ∧
      (∀ e t, ¬ F.Felt A E D g e t .joy ∧ ¬ F.Felt A E D g e t .sadness) := by
  have transition (e : F.M.Thing) (t : F.M.Time)
      (feels : F.Felt A E D g e t .joy ∨ F.Felt A E D g e t .sadness) : False := by
    exact EthicaClosed.V17NoDivineExpressionChange F.C.toThroughII.I g hg
      (J.transitionRequiresChangeInDivineExpression g e t hg feels)
  refine ⟨?_,fun e t => ⟨fun joy => transition e t (.inl joy),fun sad => transition e t (.inr sad)⟩⟩
  intro e passion
  obtain ⟨i,full,inadequate⟩ := J.passionNeedsInadequacyInThisDivineScope g e hg passion
  exact inadequate (J.truthIsAdequacyInCompleteDivineScope i full (F.C.II32 R i full).2)

theorem V17c (J : DivinePassivityScope F A E D R) (g x : F.M.Thing)
    (hg : F.M.God g) :
    ∀ e t, ¬ F.DirectedEpisode A E D g x e t .joy ∧ ¬ F.DirectedEpisode A E D g x e t .sadness := by
  intro e t
  have no := (F.V17 A E D R J g hg).2 e t
  exact ⟨fun love => no.1 love.1,fun hate => no.2 hate.1⟩

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)

def withScopedAgency (U : ScopedAgencyLaws F.affect) : ThroughIIIAgency :=
  ⟨F.persistence,U,F.C.humanOrigin,F.C.constitution,F.C.partInIntellect⟩

variable (U : ScopedAgencyLaws F.affect)
  (K : ThroughIIConstitution.CommonKnowledgeLayer F.C A)
  (Q : EssenceInvolvementBridges F.N)
  (V : DivineKnowledgeBridges F.N Q K.common A.content K.recognition)

structure AdequateDivineContemplation where
  regardsGodThroughAdequacy : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  sameEffectFollowsFromThisDivineIdea :
    ∀ h g e t i, regardsGodThroughAdequacy h g e t → E.attributesExternally h g e t →
      K.recognition.isIdeaOfFeature i (V.divineEssenceFeature g) →
      F.N.perceivesOccurrenceIdea h i → F.N.AdequateIdea i → U.causedThroughIdea h i e
  sameSadEpisodeFitsActiveAffectClassification :
    ∀ h e t, F.Felt A E D h e t .sadness → F.ImitatedFeeling A E D h e t .sadness

/-- The argument of III.1 and III.59 excludes sadness of the very
    effect explained through the adequately perceived idea, not any
    other sadness of the same person. -/
theorem V18SameAdequateOriginExcludesSadness
    (S : SadnessInScope F A E D) (h e : F.M.Thing) (i : F.M.Idea) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seen : F.N.perceivesOccurrenceIdea h i) (adequate : F.N.AdequateIdea i)
    (origin : U.causedThroughIdea h i e) : ¬ F.ImitatedFeeling A E D h e t .sadness := by
  intro sadness
  have active := (((F.withScopedAgency U).III01 h i human actual seen).2 e origin).1 adequate
  have notSad := F.III59 A E D S h e t .sadness sadness active
  exact notSad.elim (fun x => nomatch x) (fun x => nomatch x)

theorem V18 (J : AdequateDivineContemplation F A E D U K Q V)
    (S : SadnessInScope F A E D) (h g : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∀ e, J.regardsGodThroughAdequacy h g e t → ¬ F.DirectedEpisode A E D h g e t .sadness := by
  obtain ⟨_,_,_,_,_,i,_,_,_,_,_,_,feature,seen,adequate⟩ :=
    F.C.II47 A.motion A.interaction A.content Q K.common K.recognition V h g human actual hg
  intro e regarded hate
  have origin := J.sameEffectFollowsFromThisDivineIdea h g e t i regarded hate.2 feature seen adequate
  exact F.V18SameAdequateOriginExcludesSadness A E D U S h e i t human actual seen adequate origin
    (J.sameSadEpisodeFitsActiveAffectClassification h e t hate.1)

theorem V18c (J : AdequateDivineContemplation F A E D U K Q V)
    (S : SadnessInScope F A E D) (h g e : F.M.Thing) (t u : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (when : F.N.timeNoLater t u) (first : F.DirectedEpisode A E D h g e t .joy)
    (sameScopeLater : J.regardsGodThroughAdequacy h g e u) :
    F.N.timeNoLater t u ∧ F.DirectedEpisode A E D h g e t .joy ∧
      ¬ F.DirectedEpisode A E D h g e u .sadness :=
  ⟨when,first,F.V18 A E D U K Q V J S h g u human actual hg e sameScopeLater⟩

/-- The negative conclusion needs the origin of this effect and
III.59's result, rather than a positive causal classification
of every sadness. -/
theorem V18SameAdequateOriginFromIII59
    (conclusion : ∀ h x t k, F.ImitatedFeeling A E D h x t k →
      F.affect.Acts h x → k = .joy ∨ k = .desire)
    (h e : F.M.Thing) (i : F.M.Idea) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seen : F.N.perceivesOccurrenceIdea h i) (adequate : F.N.AdequateIdea i)
    (origin : U.causedThroughIdea h i e) :
    ¬ F.Felt A E D h e t .sadness := by
  intro sadness
  have active := (((F.withScopedAgency U).III01 h i human actual seen).2 e origin).1 adequate
  exact ((F.III59IffExcludesActiveSadness A E D).mp conclusion h e t sadness) active

/-- Recognition of the divine feature supplies an adequate idea.
The further bridge has to explain the exact alleged hateful
episode; the classification field in the older proof is an
instance of definitional reduction and is not used here. -/
theorem V18FromIII59Conclusion
    (regards : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop)
    (sameOrigin : ∀ h g e t i, regards h g e t → E.attributesExternally h g e t →
      K.recognition.isIdeaOfFeature i (V.divineEssenceFeature g) →
      F.N.perceivesOccurrenceIdea h i → F.N.AdequateIdea i → U.causedThroughIdea h i e)
    (conclusion : ∀ h x t k, F.ImitatedFeeling A E D h x t k →
      F.affect.Acts h x → k = .joy ∨ k = .desire)
    (h g : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∀ e, regards h g e t → ¬ F.DirectedEpisode A E D h g e t .sadness := by
  obtain ⟨_,_,_,_,_,i,_,_,_,_,_,_,feature,seen,adequate⟩ :=
    F.C.II47 A.motion A.interaction A.content Q K.common K.recognition V h g human actual hg
  intro e regarded hate
  have origin := sameOrigin h g e t i regarded hate.2 feature seen adequate
  exact F.V18SameAdequateOriginFromIII59 A E D U conclusion h e i t human actual seen adequate origin hate.1


/-- One part of the envy of affect definition 23 is sadness at
another person's imagined good fortune. This consequence of the
definition does not exhaust the full meaning of envy. -/
def EnviesThisDepictedEnjoyment
    (depictsAnotherEnjoyment : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop)
    (h other good effect : F.M.Thing) (t : F.M.Time) : Prop :=
  depictsAnotherEnjoyment h other good effect t ∧ F.Felt A E D h effect t .sadness

/-- Joy and sadness are distinct classifications of a fixed
response; the same person may have another response of an
opposite kind, as in III.17. A wish for another's good (IV.37)
is not by itself the required joy premise. -/
theorem V20NoEnvyInThisEnjoyedResponse
    (depictsAnotherEnjoyment : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop)
    (h other good effect : F.M.Thing) (t : F.M.Time)
    (joy : F.Felt A E D h effect t .joy) :
    ¬ F.EnviesThisDepictedEnjoyment A E D depictsAnotherEnjoyment h other good effect t := by
  intro envy
  have incompatible := joy.2.symm.trans envy.2.2
  exact Direction.noConfusion incompatible

/-- The III.35 scholium joins love and hatred of the same beloved
to envy of a rival. This scoped reading marks the adverse episode
which is supposed to have the same adequate origin. -/
def JealousyAtAdequatelyRegardedBeloved
    (envies : F.M.Thing → F.M.Thing → F.M.Time → Prop)
    (regards : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop)
    (h g rival : F.M.Thing) (t : F.M.Time) : Prop :=
  envies h rival t ∧
    (∃ y, F.DirectedEpisode A E D h g y t .joy) ∧
    (∃ x, regards h g x t ∧ F.DirectedEpisode A E D h g x t .sadness)

/-- V.20's named V.18 dependency excludes the jealousy whose
hatred of the beloved is attributed to the same adequate origin.
No non-rivalry or count premise is needed for this exclusion. -/
theorem V20NoJealousyThroughV18
    (envies : F.M.Thing → F.M.Thing → F.M.Time → Prop)
    (regards : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop)
    (sameOrigin : ∀ h g e t i, regards h g e t → E.attributesExternally h g e t →
      K.recognition.isIdeaOfFeature i (V.divineEssenceFeature g) →
      F.N.perceivesOccurrenceIdea h i → F.N.AdequateIdea i → U.causedThroughIdea h i e)
    (conclusion : ∀ h x t k, F.ImitatedFeeling A E D h x t k →
      F.affect.Acts h x → k = .joy ∨ k = .desire)
    (h g rival : F.M.Thing) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ¬ F.JealousyAtAdequatelyRegardedBeloved A E D envies regards h g rival t := by
  rintro ⟨_,_,x,regarded,hate⟩
  exact F.V18FromIII59Conclusion A E D U K Q V regards sameOrigin conclusion
    h g t human actual hg x regarded hate

variable (R : TruthBridges F.N)

structure RationalReciprocation where
  strivesForOrdinaryReturnWhileKeepingGod : F.M.Thing → F.M.Thing → F.M.Time → Prop
  thisRationalEndRequiresPossibleOrdinaryReturn :
    ∀ h g e t, F.M.God g → F.DirectedEpisode A E D h g e t .joy →
      strivesForOrdinaryReturnWhileKeepingGod h g t →
      ∃ y u, F.DirectedEpisode A E D g h y u .joy

/-- V.17's corollary rules out the ordinary return of love independently
    of whether the finite lover expects or strives for it. -/
theorem V19NoOrdinaryReturn (J : DivinePassivityScope F A E D R)
    (g h : F.M.Thing) (hg : F.M.God g) :
    ¬ ∃ y u, F.DirectedEpisode A E D g h y u .joy :=
  fun ⟨y,u,returns⟩ => (F.V17c A E D R J g h hg y u).1 returns

/-- At a fixed divine subject, a bridge from the attempt directly
to actual ordinary reciprocation is equivalent to denying this
attempt. It is not independent support for V.19's conclusion. -/
theorem V19FeasibilityPremiseIffNoAim (J : DivinePassivityScope F A E D R)
    (g h : F.M.Thing) (hg : F.M.God g) (attempt : Prop) :
    (attempt → ∃ y u, F.DirectedEpisode A E D g h y u .joy) ↔ ¬ attempt := by
  have impossible := F.V19NoOrdinaryReturn A E D R J g h hg
  exact ⟨fun makesReturn tries => impossible (makesReturn tries),fun no tries => (no tries).elim⟩

theorem V19 (J : DivinePassivityScope F A E D R) (B : RationalReciprocation F A E D)
    (h g e : F.M.Thing) (t : F.M.Time) (hg : F.M.God g)
    (loves : F.DirectedEpisode A E D h g e t .joy) :
    (¬ ∃ y u, F.DirectedEpisode A E D g h y u .joy) ∧
      ¬ B.strivesForOrdinaryReturnWhileKeepingGod h g t := by
  have impossible := F.V19NoOrdinaryReturn A E D R J g h hg
  exact ⟨impossible,fun strives =>
    impossible (B.thisRationalEndRequiresPossibleOrdinaryReturn h g e t hg loves strives)⟩

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
  (V : ImaginedFates F A E D P R) (U : SocialImageTransfer F A E D P R V)
  (K : ImitationConditions F A E D P R V U)
  (C : ReciprocalImages F A E D P R V U K)
  (B : ConcurrentAffectCauses F)

/-- The III.31 route used in the printed positive argument of V.20.
This concludes retention and fresh support for exactly the same
object. The registered image is not a measurement and no appeal
to V.8, a power order, or envy hypotheses is made here. -/
theorem V20SameGoodImaginedSupport
    (h g b k y : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (other : F.N.Body k)
    (affects : A.imagination.affectAt b k o t) (unblocked : ¬ A.imagination.blocksPresence h k t)
    (similar : K.similarBodies b k) (neutral : K.neutralToward h k t)
    (depicted : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h k i t →
      K.depictsAffect h i k y t .joy)
    (sameGood : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h k i t →
      C.directsTowards h i k g t .loves)
    (previous : F.Holds A E D h g t .loves)
    (oldSupport : C.contributionSupport h g .loves F.M.actualCase) :
    F.Holds A E D h g t .loves ∧
    C.contributionSupport h g .loves F.M.actualCase ∧ C.freshSupport h k g .loves F.M.actualCase :=
  F.III31 A E D P R V U K C h g b k y g o t .loves human actual hg own other affects
    unblocked similar neutral depicted sameGood previous oldSupport

/-- V.20's support step, when the matching episode is given. Unlike
deriving that episode by III.27, this step does not require neutrality
toward the imagined person. It still needs the same object, response
and feeling and makes no claim about an arbitrary nonneutral observer. -/
theorem V20SupportAtMatchedImitatedEpisode (h g b k x : F.M.Thing)
    (i : F.M.Idea) (t : F.M.Time)
    (directs : C.directsTowards h i k g t .loves)
    (same : K.responseOfSameKind b i x .joy)
    (felt : F.ImitatedFeeling A E D h x t .joy)
    (previous : F.Holds A E D h g t .loves)
    (oldSupport : C.contributionSupport h g .loves F.M.actualCase) :
    F.Holds A E D h g t .loves ∧
    C.contributionSupport h g .loves F.M.actualCase ∧ C.freshSupport h k g .loves F.M.actualCase :=
  F.III31Support A E D P R V U K C h k g t .loves previous oldSupport
    (F.III31OnMatchedImitatedEpisode A E D P R V U K C h b k g x i t .loves directs same felt).2

structure SharedSupportOfDivineLove where
  welcomesOthersEnjoyment : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  sharedWithoutRivalry : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  enviousOfSameGood : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  jealousOfSameLove : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  envyOpposesTheOthersEnjoyment :
    ∀ h k g t, enviousOfSameGood h k g t → ¬ welcomesOthersEnjoyment h k g
  jealousyRequiresRivalryHere :
    ∀ h k g t, jealousOfSameLove h k g t → ¬ sharedWithoutRivalry h k g
  freshImageSupportAddsToThisSameLove :
    ∀ h k g e f o (S T : F.M.Thing → Prop),
      C.contributionSupport h g .loves F.M.actualCase →
      C.freshSupport h k g .loves F.M.actualCase → B.explainsAsJointCause e o S →
      B.explainsAsJointCause f o T → (∀ x, S x → T x) → T k

/-- Once the old love and its newly supported continuation are
    specified, V.8 compares the same operation on strictly enlarged
    contributors. Welcoming and non-rivalry are not used in this step. -/
theorem V20StrengthFromNewJointCause (J : SharedSupportOfDivineLove F A E D P R V U K C B)
    (h k g e f : F.M.Thing) (p : F.M.Operation) (S T : F.M.Thing → Prop)
    (base : C.contributionSupport h g .loves F.M.actualCase)
    (added : C.freshSupport h k g .loves F.M.actualCase)
    (old : B.explainsAsJointCause e p S) (fresh : B.explainsAsJointCause f p T)
    (retains : ∀ x, S x → T x) (notOld : ¬ S k)
    (finite : ∀ x, T x → F.M.FiniteDeterminate x) :
    B.strongerInSameRespect p f e := by
  have participates := J.freshImageSupportAddsToThisSameLove h k g e f p S T base added old fresh retains
  exact (F.V08 B e f p S T k old fresh retains participates notOld finite).2

theorem V20 (J : SharedSupportOfDivineLove F A E D P R V U K C B)
    (h g b k y e f : F.M.Thing) (o p : F.M.Operation) (t : F.M.Time)
    (S T : F.M.Thing → Prop)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (other : F.N.Body k)
    (affects : A.imagination.affectAt b k o t) (unblocked : ¬ A.imagination.blocksPresence h k t)
    (similar : K.similarBodies b k) (neutral : K.neutralToward h k t)
    (depicted : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h k i t →
      K.depictsAffect h i k y t .joy)
    (directed : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h k i t →
      C.directsTowards h i k g t .loves)
    (previous : F.Holds A E D h g t .loves) (oldCause : C.contributionSupport h g .loves F.M.actualCase)
    (welcomes : J.welcomesOthersEnjoyment h k g) (nonrival : J.sharedWithoutRivalry h k g)
    (old : B.explainsAsJointCause e p S) (fresh : B.explainsAsJointCause f p T)
    (retains : ∀ x, S x → T x) (notOld : ¬ S k)
    (finite : ∀ x, T x → F.M.FiniteDeterminate x) :
    ¬ J.enviousOfSameGood h k g t ∧ ¬ J.jealousOfSameLove h k g t ∧
      F.Holds A E D h g t .loves ∧ B.strongerInSameRespect p f e := by
  obtain ⟨love,base,added⟩ := F.V20SameGoodImaginedSupport A E D P R V U K C h g b k y o t
    human actual hg own other affects unblocked similar neutral depicted directed previous oldCause
  exact ⟨fun envy => J.envyOpposesTheOthersEnjoyment h k g t envy welcomes,
    fun jealousy => J.jealousyRequiresRivalryHere h k g t jealousy nonrival,
    love,F.V20StrengthFromNewJointCause A E D P R V U K C B J h k g e f p S T
      base added old fresh retains notOld finite⟩

end EthicaClosed.ThroughIIIEmbodied

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : ThroughIIConstitution) (A : AffectionLayer F)
  (P : DatedPresentationLaws F A)

structure BodilyDurationOfImagination where
  imaginesAt : F.M.Thing → F.M.Thing → F.M.Time → Prop
  actualBodilyCarrierAt : F.M.Thing → F.M.Thing → F.M.Idea → F.M.Time → Prop
  imaginationUsesPresentBodilyCarrier :
    ∀ h b e t, F.N.directMindObject h b → imaginesAt h e t →
      ∃ i, F.N.perceivesOccurrenceIdea h i ∧ P.treatsAsActual h e i t ∧ actualBodilyCarrierAt h b i t
  recollectionUsesPresentBodilyCarrier :
    ∀ h b e t, F.N.directMindObject h b → A.imagination.remembersAt h e t →
      ∃ i, F.N.perceivesOccurrenceIdea h i ∧ actualBodilyCarrierAt h b i t
  presentCarrierRequiresOwnBodyDuration :
    ∀ h b i t, F.N.directMindObject h b → actualBodilyCarrierAt h b i t →
      F.M.existsAtTime F.M.actualCase t b

/-- In the recall branch, it is the person's bodily carrier that
    must endure. No current existence of the recalled target is used. -/
theorem V21RecallNeedsOwnCarrier (B : BodilyDurationOfImagination F A P)
    (h b e : F.M.Thing) (t : F.M.Time) (own : F.N.directMindObject h b)
    (recall : A.imagination.remembersAt h e t) :
    F.M.existsAtTime F.M.actualCase t b ∧
      ∃ i, F.N.perceivesOccurrenceIdea h i ∧ B.actualBodilyCarrierAt h b i t := by
  obtain ⟨i,seen,carrier⟩ := B.recollectionUsesPresentBodilyCarrier h b e t own recall
  exact ⟨B.presentCarrierRequiresOwnBodyDuration h b i t own carrier,i,seen,carrier⟩

theorem V21 (B : BodilyDurationOfImagination F A P)
    (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b, F.N.directMindObject h b ∧ ∀ e t,
      (e ≠ b → B.imaginesAt h e t → F.M.existsAtTime F.M.actualCase t b ∧
        ∃ i s o, P.sourceNotLater s t ∧ F.M.existsAtTime F.M.actualCase s e ∧
          A.imagination.affectAt b e o s ∧ F.N.occurrenceRepresentedBy i b o) ∧
      (B.imaginesAt h e t → F.M.existsAtTime F.M.actualCase t b) ∧
      (A.imagination.remembersAt h e t → F.M.existsAtTime F.M.actualCase t b) := by
  obtain ⟨b,own,history⟩ := F.II26 A P h g human actual hg
  refine ⟨b,own,fun e t => ⟨?_,?_,?_⟩⟩
  · intro diff im
    obtain ⟨i,seen,presents,carrier⟩ := B.imaginationUsesPresentBodilyCarrier h b e t own im
    obtain ⟨s,o,source,existed,aff,rep⟩ := history e i t diff seen presents
    exact ⟨B.presentCarrierRequiresOwnBodyDuration h b i t own carrier,i,s,o,source,existed,aff,rep⟩
  · intro im
    obtain ⟨i,_,_,carrier⟩ := B.imaginationUsesPresentBodilyCarrier h b e t own im
    exact B.presentCarrierRequiresOwnBodyDuration h b i t own carrier
  · intro recollect
    exact (F.V21RecallNeedsOwnCarrier A P B h b e t own recollect).1

end EthicaClosed.ThroughIIConstitution

namespace EthicaClosed.ThroughII
open EthicaPartII
variable (F : ThroughII)

structure IncreasingSingularUnderstanding (Stage : Type _ := F.M.Case) where
  graspsMoreFully : F.M.Thing → F.M.Thing → Stage → Stage → Prop
  understandsExpressionBetter : F.M.Thing → F.M.Thing → F.M.Attribute → Stage → Stage → Prop
  understandsGodBetter : F.M.Thing → F.M.Thing → Stage → Stage → Prop
  improvementReachesDeterminateExpression :
    ∀ h x a s t, F.M.expressesAttributeDeterminately x a → graspsMoreFully h x s t →
      understandsExpressionBetter h x a s t
  greaterUnderstandingOfSameExpressionRevealsGod :
    ∀ h x g a s t, F.M.God g → F.M.isAffectionOf x g → F.M.AttributeOf a g →
      understandsExpressionBetter h x a s t → understandsGodBetter h g s t

/-- The particular attribute expressed by the actual target is fixed
    before the step from grasping that expression to understanding God. -/
theorem V24ImprovedGraspOfExpression {Stage : Type _}
    (B : IncreasingSingularUnderstanding F Stage) (h x : F.M.Thing)
    (s t : Stage) (actual : F.M.Exists x) (notGod : ∀ g, F.M.God g → x ≠ g)
    (more : B.graspsMoreFully h x s t) :
    ∃ g a, F.M.God g ∧ F.M.isAffectionOf x g ∧ F.M.AttributeOf a g ∧
      F.M.expressesAttributeDeterminately x a ∧ B.understandsExpressionBetter h x a s t := by
  obtain ⟨g,hg,all⟩ := EthicaPartI.Extended.I25c F.I
  obtain ⟨mode,a,attr,_,expression⟩ := all x actual (notGod g hg)
  exact ⟨g,a,hg,mode,attr,expression,B.improvementReachesDeterminateExpression h x a s t expression more⟩

theorem V24 {Stage : Type _} (B : IncreasingSingularUnderstanding F Stage) (h x : F.M.Thing)
    (s t : Stage) (actual : F.M.Exists x) (notGod : ∀ g, F.M.God g → x ≠ g)
    (more : B.graspsMoreFully h x s t) :
    ∃ g a, F.M.God g ∧ F.M.AttributeOf a g ∧
      B.understandsExpressionBetter h x a s t ∧ B.understandsGodBetter h g s t := by
  obtain ⟨g,a,hg,mode,attr,_,grasp⟩ := F.V24ImprovedGraspOfExpression B h x s t actual notGod more
  exact ⟨g,a,hg,attr,grasp,B.greaterUnderstandingOfSameExpressionRevealsGod h x g a s t hg mode attr grasp⟩

end EthicaClosed.ThroughII

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency)
  (K : KnowledgeRoutes F.N)
  (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
  (H : HighestCognitionLaws F U)

structure HighestIntuitiveEffort where
  realizesThirdThroughAttribute : F.M.Thing → F.M.Thing → F.M.Attribute → F.M.Idea → Prop
  effortAtMost : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  highestVirtueCanProceedThroughDivineAttribute :
    ∀ h g i e, F.M.God g → F.M.ideatum i = .existence g → F.V.evaluation.VirtuousPower h e →
      H.cognitiveTargetOfEffect h e g →
      ∃ a q, F.M.AttributeOf a g ∧ realizesThirdThroughAttribute h e a q ∧
        IsKind F.N K h q .third
  rankOfVirtuousEffectTransfersToSameEffort :
    ∀ h x e, F.V.effort.effectOfPersistence h x → F.V.effort.effectOfPersistence h e →
      H.virtueAtMost h x e → effortAtMost h x e

/-- For a nominated virtuous effect and a third-kind cognition,
    IV.22c and II.41 give effort and accessible adequacy without
    ranking the effect. -/
theorem V25EffortAndAdequacyBeforeRanking
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R)
    (B : KnowledgeKindBridges F.N K R E)
    (h e : F.M.Thing) (q : F.M.Idea) (finite : F.M.FiniteDeterminate h)
    (virtue : F.V.evaluation.VirtuousPower h e) (kind : IsKind F.N K h q .third) :
    F.V.effort.effectOfPersistence h e ∧ F.N.perceivesOccurrenceIdea h q ∧
      F.N.AdequateIdea q := by
  have effort := (F.V.IV22cForVirtue h e finite virtue).2.1
  obtain ⟨seen,adequate,_⟩ := B.b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea h q (.inr kind)
  exact ⟨effort,seen,adequate⟩

/-- An actual third-kind derivation can supply the idea of a
    virtuous act without ranking its object or declaring it a good.
    The act found by III.1 must be kept for IV.23 and IV.22c. -/
theorem V25EffortFromActuallyDerivedThirdKind
    (A : F.asAgency.ConstitutionalContext) (D : DerivationBridges F.N)
    (h : F.M.Thing) (ps : List F.M.Idea) (q : F.M.Idea)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h)
    (kind : IsKind F.N K h q .third) (step : D.followsInMind ps q h)
    (premises : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p) :
    IsKind F.N K h q .third ∧ F.N.AdequateIdea q ∧
      ∃ e, F.agency.causedThroughIdea h q e ∧ F.V.evaluation.VirtuousPower h e ∧
        F.V.effort.effectOfPersistence h e := by
  obtain ⟨seen,adequate⟩ := (F.asAgency.atConstitution A).II40 D h ps q human finite.1 step premises
  obtain ⟨e,source⟩ := (F.asAgency.III01 h q human finite.1 seen).1
  have virtue := (F.IV23 h e q human finite.1 seen source).2 adequate
  exact ⟨kind,adequate,e,source,virtue,(F.V.IV22cForVirtue h e finite virtue).2.1⟩

theorem V25 (A : F.asAgency.ConstitutionalContext)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (B : KnowledgeKindBridges F.N K R E)
    (C : ThroughIIConstitution.ReflectedCertaintyLaws (F.asAgency.atConstitution A) R)
    (L : CertainUtilityLaws F A R K C U) (J : HighestIntuitiveEffort F K U H)
    (h : F.M.Thing) (human : F.N.human h) (finite : F.M.FiniteDeterminate h) :
    ∃ g a e q, F.M.God g ∧ F.M.AttributeOf a g ∧ F.V.evaluation.VirtuousPower h e ∧
      F.V.effort.effectOfPersistence h e ∧ J.realizesThirdThroughAttribute h e a q ∧
      IsKind F.N K h q .third ∧ F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q ∧
      ∀ x, F.V.evaluation.VirtuousPower h x → (∃ y, H.cognitiveTargetOfEffect h x y) →
        H.virtueAtMost h x e ∧ J.effortAtMost h x e := by
  obtain ⟨g,i,e,hg,tag,_,virt,target,_,max⟩ := F.IV28 A R E X K B C U L H h human finite
  obtain ⟨a,q,attr,intuitive,kind⟩ :=
    J.highestVirtueCanProceedThroughDivineAttribute h g i e hg tag virt target
  obtain ⟨effort,seen,adequate⟩ := F.V25EffortAndAdequacyBeforeRanking K R E B h e q finite virt kind
  refine ⟨g,a,e,q,hg,attr,virt,effort,intuitive,kind,seen,adequate,?_⟩
  intro x vx cogn
  have ex := (F.V.IV22cForVirtue h x finite vx).2.1
  exact ⟨max x vx cogn,J.rankOfVirtuousEffectTransfersToSameEffort h x e ex effort (max x vx cogn)⟩

end EthicaClosed.ThroughIVAgency

namespace EthicaClosed.ThroughII
open EthicaPartII
variable (F : ThroughII)

structure AptitudeForIntuition (Stage : Type _ := F.M.Case) where
  betterDisposedFor : F.M.Thing → F.M.Thing → Stage → Stage → Prop
  moreDeterminedToUnderstand : F.M.Thing → F.M.Thing → Stage → Stage → Prop
  desiresThatUnderstandingMore : F.M.Thing → F.M.Thing → Stage → Stage → Prop
  sameIntuitiveEnd : F.M.Thing → F.M.Thing → Stage → Stage → Prop
  largerAptitudeIsMoreDeterminationInSameRespect :
    ∀ h x s t, sameIntuitiveEnd h x s t → betterDisposedFor h x s t →
      moreDeterminedToUnderstand h x s t
  determinationForSameOperationOrdersDesire :
    ∀ h x s t, sameIntuitiveEnd h x s t → moreDeterminedToUnderstand h x s t →
      desiresThatUnderstandingMore h x s t

theorem V26 {Stage : Type _} (J : AptitudeForIntuition F Stage) (h x : F.M.Thing) (s t : Stage)
    (same : J.sameIntuitiveEnd h x s t) (better : J.betterDisposedFor h x s t) :
    J.moreDeterminedToUnderstand h x s t ∧ J.desiresThatUnderstandingMore h x s t :=
  let determined := J.largerAptitudeIsMoreDeterminationInSameRespect h x s t same better
  ⟨determined,J.determinationForSameOperationOrdersDesire h x s t same determined⟩

end EthicaClosed.ThroughII

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : ThroughIIConstitution)
  (K : KnowledgeRoutes F.N) (R : TruthBridges F.N)
  (C : ReflectedCertaintyLaws F R)

structure IntuitiveSatisfaction where
  atCognitiveUpperBound : F.M.Thing → F.M.Idea → Prop
  attainsCognitivePerfection : F.M.Thing → F.M.Idea → Prop
  greatestJoyInThisComparison : F.M.Thing → F.M.Idea → Prop
  knowsOwnPowerInThisReflection : F.M.Thing → F.M.Idea → F.M.Idea → Prop
  greatestSatisfactionInThisComparison : F.M.Thing → F.M.Idea → Prop
  thirdKindAtUpperBoundRealizesPerfection :
    ∀ h q, IsKind F.N K h q .third → atCognitiveUpperBound h q → attainsCognitivePerfection h q
  realizedPerfectionGivesGreatestJoy :
    ∀ h q, attainsCognitivePerfection h q → greatestJoyInThisComparison h q
  certifiedReflectionShowsOwnPower :
    ∀ h q k, C.certainOf h q → F.M.ideatum k = .existence (F.N.ideaMode q) →
      F.N.perceivesOccurrenceIdea h k → F.N.AdequateIdea k → knowsOwnPowerInThisReflection h q k
  greatestJoyWithSelfReflectionIsGreatestSatisfaction :
    ∀ h q k, greatestJoyInThisComparison h q → knowsOwnPowerInThisReflection h q k →
      greatestSatisfactionInThisComparison h q

/-- II.43's reflexive route and the law identifying one's own power
    do not depend on a comparison-maximal feeling. -/
theorem V27OwnPowerBeforeMaximalSatisfaction (B : IntuitiveSatisfaction F K R C)
    (h g : F.M.Thing) (q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (finite : F.M.FiniteDeterminate (F.N.ideaMode q)) (seen : F.N.perceivesOccurrenceIdea h q)
    (truth : F.M.isTrueIdea q) (here : C.hasTruthInThisPerspective h q) :
    ∃ k, F.M.ideatum k = .existence (F.N.ideaMode q) ∧
      F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k ∧ B.knowsOwnPowerInThisReflection h q k := by
  obtain ⟨certain,k,tag,_,access,adequate,_⟩ := F.II43 R C h g q human actual hg finite seen truth here
  exact ⟨k,tag,access,adequate,B.certifiedReflectionShowsOwnPower h q k certain tag access adequate⟩

theorem V27 (B : IntuitiveSatisfaction F K R C)
    (h g : F.M.Thing) (q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (finite : F.M.FiniteDeterminate (F.N.ideaMode q)) (seen : F.N.perceivesOccurrenceIdea h q)
    (truth : F.M.isTrueIdea q) (here : C.hasTruthInThisPerspective h q)
    (third : IsKind F.N K h q .third) (maximal : B.atCognitiveUpperBound h q) :
    B.greatestJoyInThisComparison h q ∧
      ∃ k, B.knowsOwnPowerInThisReflection h q k ∧ B.greatestSatisfactionInThisComparison h q := by
  have top := B.realizedPerfectionGivesGreatestJoy h q (B.thirdKindAtUpperBoundRealizesPerfection h q third maximal)
  obtain ⟨k,_,_,_,self⟩ := F.V27OwnPowerBeforeMaximalSatisfaction K R C B h g q
    human actual hg finite seen truth here
  exact ⟨top,k,self,B.greatestJoyWithSelfReflectionIsGreatestSatisfaction h q k top self⟩

variable (E : ErrorVocabulary F.N R)
variable (L : KnowledgeKindBridges F.N K R E) (D : DerivationBridges F.N)

structure DesireForIntuitiveDerivation where
  desiresThrough : F.M.Thing → F.M.Idea → Prop
  producesIntuitiveUnderstandingFrom : F.M.Thing → F.M.Idea → F.M.Idea → Prop
  productiveIntuitiveDesireNeedsAdequateSource :
    ∀ h i, desiresThrough h i → F.N.AdequateIdea i
  carriedThroughThisSecondKindPremise :
    ∀ h i q ps, IsKind F.N K h i .second → i ∈ ps → D.followsInMind ps q h →
      IsKind F.N K h q .third → F.N.perceivesOccurrenceIdea h q → F.N.AdequateIdea q →
      producesIntuitiveUnderstandingFrom h i q
  realizesDesireForThisKnowledge :
    ∀ h i q, producesIntuitiveUnderstandingFrom h i q → desiresThrough h i

/-- The positive V.28 route uses a rational premise actually in
    the derivation. It does not appeal to the separate first-kind exclusion. -/
theorem V28FromActualRationalPremise (B : DesireForIntuitiveDerivation F K D)
    (h : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (ps : List F.M.Idea) (i q : F.M.Idea)
    (second : IsKind F.N K h i .second) (member : i ∈ ps)
    (derives : D.followsInMind ps q h) (third : IsKind F.N K h q .third)
    (premises : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p) :
    F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q ∧
      B.producesIntuitiveUnderstandingFrom h i q ∧ B.desiresThrough h i := by
  have reachable := F.II40 D h ps q human actual derives premises
  have source := B.carriedThroughThisSecondKindPremise h i q ps second member derives third reachable.1 reachable.2
  exact ⟨reachable.1,reachable.2,source,B.realizesDesireForThisKnowledge h i q source⟩

include L in
theorem V28 (B : DesireForIntuitiveDerivation F K D)
    (h : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (ps : List F.M.Idea) (i q : F.M.Idea)
    (second : IsKind F.N K h i .second) (member : i ∈ ps)
    (derives : D.followsInMind ps q h) (third : IsKind F.N K h q .third)
    (premises : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p) :
    (∀ j, IsKind F.N K h j .first → ¬ (IsKind F.N K h j .second ∨ IsKind F.N K h j .third) →
      ¬ B.desiresThrough h j) ∧
      (B.producesIntuitiveUnderstandingFrom h i q ∧ B.desiresThrough h i) := by
  have constructive := F.V28FromActualRationalPremise K D B h human actual ps i q second member derives third premises
  exact ⟨fun j first only desired =>
    L.b42NoFirstOriginAloneSuffices h j first only (B.productiveIntuitiveDesireNeedsAdequateSource h j desired),
    constructive.2.2⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIIEmbodied.V18SameAdequateOriginFromIII59
#print axioms EthicaClosed.ThroughIIIEmbodied.V18FromIII59Conclusion

#print axioms EthicaClosed.ThroughIIIEmbodied.V08AdditiveNewCauseExactlyPositive

#print axioms EthicaClosed.ThroughIIIEmbodied.V20SameGoodImaginedSupport

#print axioms EthicaClosed.ThroughIIIEmbodied.V20NoJealousyThroughV18

#print axioms EthicaClosed.ThroughIIIEmbodied.V20NoEnvyInThisEnjoyedResponse

#print axioms EthicaClosed.ThroughIIIEmbodied.V20SupportAtMatchedImitatedEpisode

#print axioms EthicaClosed.ThroughIIIEmbodied.V19FeasibilityPremiseIffNoAim
