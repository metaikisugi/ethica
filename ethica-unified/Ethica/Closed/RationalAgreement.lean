import Ethica.Closed.PassionOpposition
import Ethica.PartIV.SocialAgreement

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency)
  (L : EthicaPartIV.Agreement F.V.evaluation F.V.effort)
  (K : KnowledgeRoutes F.N)

/-- Reasons and evaluations are tracked at the same operation,
rather than transferring anything about the whole person. -/
structure RationalAgreementLaws where
  directedBy : F.M.Thing → F.M.Operation → F.M.Idea → Prop
  productOf : F.M.Thing → F.M.Operation → F.M.Thing → Prop
  reasonInThisOperation :
    ∀ h o i, directedBy h o i → IsKind F.N K h i .second
  rationalProductIsGoodForCounterpart :
    ∀ h k x o i j, F.N.human h → F.N.human k →
      directedBy h o i → directedBy k o j → productOf k o x →
      F.M.isTrueIdea i → F.M.isTrueIdea j → L.goodAt h x o
  agreementWithProductTransfersToItsProducer :
    ∀ h k x o i j, directedBy h o i → directedBy k o j → productOf k o x →
      L.agrees h x o → L.agrees h k o

theorem IV35 (A : F.asAgency.ConstitutionalContext) (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (B : KnowledgeKindBridges F.N K R E) (U : SharedUsefulnessLaws F L)
    (P : RationalAgreementLaws F L K)
    (g h k x : F.M.Thing) (a b : F.M.Attribute) (o : F.M.Operation)
    (i j : F.M.Idea) (w : F.M.Case) (admissible : F.M.isCase w)
    (n : F.M.FiniteOperativeState w) (samePerson : n.val.1 = h) (god : F.M.God g)
    (ah : F.M.Exists h) (ak : F.M.Exists k) (mh : F.M.Mode h)
    (ga : F.M.AttributeOf a g) (ha : F.M.ofAttribute h a) (xb : F.M.ofAttribute x b)
    (finite : F.M.FiniteDeterminate x) (hh : F.N.human h) (hk : F.N.human k)
    (rh : P.directedBy h o i) (rk : P.directedBy k o j) (effect : P.productOf k o x) :
    L.goodAt h x o ∧ L.agrees h k o := by
  let C := F.asAgency.atConstitution A
  have th := (C.II41 R E X K B h hh ah i).2 (.inl (P.reasonInThisOperation h o i rh))
  have tk := (C.II41 R E X K B k hk ak j).2 (.inl (P.reasonInThisOperation k o j rk))
  have good := P.rationalProductIsGoodForCounterpart h k x o i j hh hk rh rk effect th tk
  have same := (F.IV31c L U g h x a b o w admissible n samePerson god ah mh ga ha xb finite).mp good
  exact ⟨good,P.agreementWithProductTransfersToItsProducer h k x o i j rh rk effect same⟩

/-- The observed idea must be the source of this person's effect.
A shared idea does not identify the two effects or the operation
at which one person's product acts on the other's body. -/
structure ReasonedDeedWitness (h e : F.M.Thing) (i : F.M.Idea) : Prop where
  human : F.N.human h
  finite : F.M.FiniteDeterminate h
  seen : F.N.perceivesOccurrenceIdea h i
  origin : F.agency.causedThroughIdea h i e
  adequate : F.N.AdequateIdea i

theorem IV35ReasonedDeedsAndScopedCounterpartGood
    (serves : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Operation → Prop)
    (h k e f b x : F.M.Thing) (i : F.M.Idea) (o : F.M.Operation)
    (left : F.ReasonedDeedWitness h e i) (right : F.ReasonedDeedWitness k f i)
    (produces : F.M.causes k (.operation x o))
    (finiteProduct : F.M.FiniteDeterminate x) (hit : F.BodilyEffectWitness h b x o)
    (transfer : F.BodilyEffectWitness h b x o → F.V.effort.tendsToPersist x → serves h b x o)
    (certifies : serves h b x o →
      F.V.evaluation.usefulTo h x ∧ F.V.evaluation.certainlyKnowsUseful h x) :
    F.V.practical.reasonDirects h e ∧ F.V.practical.reasonDirects k f ∧
    F.M.causes k (.operation x o) ∧ serves h b x o ∧ F.V.evaluation.Good h x := by
  have rh := (F.IV24FromIdea h e i left.human left.finite left.seen left.origin).mp left.adequate
  have rk := (F.IV24FromIdea k f i right.human right.finite right.seen right.origin).mp right.adequate
  exact ⟨rh.1,rk.1,produces,F.IV31GoodFromWitnessedTransfer serves h b x o finiteProduct hit transfer certifies⟩

/-- Ordinal comparisons are explicit and separate from the pointwise
agreement result. The degrees are representatives, not measured affects. -/
structure RationalComparisonLaws (P : RationalAgreementLaws F L K) where
  rationalCounterpartBoundsComparableAgreement :
    ∀ h k y o r i j, P.directedBy h o i → P.directedBy k o j →
      L.agrees h k o → L.agrees h y r →
      L.agreementDegree h y ≤ L.agreementDegree h k
  greaterVirtueImprovesAgreementUnderMatchedReason :
    ∀ p h k o r i j m, P.directedBy p o i → P.directedBy p r i →
      P.directedBy h o j → P.directedBy k r m →
      L.agrees p h o → L.agrees p k r →
      F.V.practical.virtueDegree h < F.V.practical.virtueDegree k →
      L.agreementDegree p h ≤ L.agreementDegree p k

theorem IV35c1 (A : F.asAgency.ConstitutionalContext) (R : TruthBridges F.N)
    (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (B : KnowledgeKindBridges F.N K R E) (U : SharedUsefulnessLaws F L)
    (P : RationalAgreementLaws F L K) (J : RationalComparisonLaws F L K P)
    (g h k x y : F.M.Thing) (a b : F.M.Attribute) (o r : F.M.Operation)
    (i j : F.M.Idea) (w : F.M.Case) (admissible : F.M.isCase w)
    (n : F.M.FiniteOperativeState w) (samePerson : n.val.1 = h) (god : F.M.God g)
    (ah : F.M.Exists h) (ak : F.M.Exists k) (mh : F.M.Mode h)
    (ga : F.M.AttributeOf a g) (ha : F.M.ofAttribute h a) (xb : F.M.ofAttribute x b)
    (finite : F.M.FiniteDeterminate x) (hh : F.N.human h) (hk : F.N.human k)
    (rh : P.directedBy h o i) (rk : P.directedBy k o j) (effect : P.productOf k o x)
    (compare : L.agrees h y r) :
    L.usefulnessDegree h y ≤ L.usefulnessDegree h k := by
  have same := (F.IV35 L K A R E X B U P g h k x a b o i j w admissible n samePerson god
    ah ak mh ga ha xb finite hh hk rh rk effect).2
  exact L.b31cRankComparisonPreservesNoMoreThanAgreement h y k ⟨r,compare⟩ ⟨o,same⟩
    (J.rationalCounterpartBoundsComparableAgreement h k y o r i j rh rk same compare)

theorem IV35c2 (P : RationalAgreementLaws F L K) (J : RationalComparisonLaws F L K P)
    (p h k : F.M.Thing) (o r : F.M.Operation) (i j m : F.M.Idea)
    (finite : F.M.FiniteDeterminate h)
    (p₁ : P.directedBy p o i) (p₂ : P.directedBy p r i)
    (rh : P.directedBy h o j) (rk : P.directedBy k r m)
    (ph : L.agrees p h o) (pk : L.agrees p k r)
    (gain : F.V.practical.preservativeCapacity h < F.V.practical.preservativeCapacity k) :
    L.usefulnessDegree p h ≤ L.usefulnessDegree p k := by
  have virtue := (F.V.IV20 h k finite).2.1 gain
  have agreement := J.greaterVirtueImprovesAgreementUnderMatchedReason p h k o r i j m
    p₁ p₂ rh rk ph pk virtue
  exact L.b31cRankComparisonPreservesNoMoreThanAgreement p h k ⟨o,ph⟩ ⟨r,pk⟩ agreement

end EthicaClosed.ThroughIVAgency
