import Ethica.Closed.ScopeOfDesire

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII EthicaPartIII
variable (F : EthicaClosed.ThroughIIConstitution)

structure TemporalLabels where
  assigned : F.M.Thing → F.M.Idea → TimeReference → Prop

structure RationalTimeProfile (R : TruthBridges F.N) (C : ReflectedCertaintyLaws F R)
    (V : KnowledgeRoutes F.N) (Q : NecessityViewBridges F.N V)
    (A : AtemporalReasonLaws F V Q) (h x : F.M.Thing) (i : F.M.Idea) : Prop where
  aspect : A.underAspect h x i
  trueIdea : F.M.isTrueIdea i
  certain : C.certainOf h i
  adequate : F.N.AdequateIdea i

/-- A single existence-target rational idea has this profile
without any hypothesis assigning a temporal label to it. -/
theorem IV62ProfileWithoutTemporalLabel
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (V : KnowledgeRoutes F.N) (K : KnowledgeKindBridges F.N V R E)
    (Q : NecessityViewBridges F.N V) (L : AtemporalReasonLaws F V Q)
    (C : ReflectedCertaintyLaws F R)
    (g h x : F.M.Thing) (i : F.M.Idea)
    (hg : F.M.God g) (human : F.N.human h) (actual : F.M.Exists h)
    (hx : F.M.Exists x) (different : x ≠ g) (tag : F.M.ideatum i = .existence x)
    (reason : IsKind F.N V h i .second) (finite : F.M.FiniteDeterminate (F.N.ideaMode i))
    (here : C.hasTruthInThisPerspective h i) : RationalTimeProfile F R C V Q L h x i := by
  obtain ⟨truth,aspect⟩ := F.II44c2 R E X V K Q L g h x i hg human actual hx different tag reason
  obtain ⟨seen,ad,_⟩ := K.b41ReasonOrIntuitionSuppliesAdequateAccessibleIdea h i (.inl reason)
  exact ⟨aspect,truth,(F.II43 R C h g i human actual hg finite seen truth here).1,ad⟩

theorem IV62 (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (V : KnowledgeRoutes F.N) (K : KnowledgeKindBridges F.N V R E)
    (Q : NecessityViewBridges F.N V) (L : AtemporalReasonLaws F V Q)
    (C : ReflectedCertaintyLaws F R) (J : TemporalLabels F)
    (g h x : F.M.Thing) (i j : F.M.Idea) (u v : TimeReference)
    (hg : F.M.God g) (human : F.N.human h) (actual : F.M.Exists h)
    (hx : F.M.Exists x) (different : x ≠ g)
    (_dateI : J.assigned h i u) (_dateJ : J.assigned h j v)
    (ri : F.M.ideatum i = .existence x) (rj : F.M.ideatum j = .existence x)
    (reasonI : IsKind F.N V h i .second) (reasonJ : IsKind F.N V h j .second)
    (fi : F.M.FiniteDeterminate (F.N.ideaMode i)) (fj : F.M.FiniteDeterminate (F.N.ideaMode j))
    (hi : C.hasTruthInThisPerspective h i) (hj : C.hasTruthInThisPerspective h j) :
    RationalTimeProfile F R C V Q L h x i ∧ RationalTimeProfile F R C V Q L h x j ∧
      (∀ m, F.N.genuineIntrinsicIdeaMark m →
        (F.N.hasIntrinsicIdeaMark i m ↔ F.N.hasIntrinsicIdeaMark j m)) := by
  have p := F.IV62ProfileWithoutTemporalLabel R E X V K Q L C g h x i hg human actual hx different ri reasonI fi hi
  have q := F.IV62ProfileWithoutTemporalLabel R E X V K Q L C g h x j hg human actual hx different rj reasonJ fj hj
  exact ⟨p,q,fun m hm => ⟨fun _ => q.adequate m hm,fun _ => p.adequate m hm⟩⟩

end EthicaClosed.ThroughIIConstitution

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
  (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M)

structure FearGuidance where
  doesThisGoodToAvoid : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  movedToThisGoodBy : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop

include B in
theorem IV63 (S : SadnessInScope F A E D)
    (J : FearGuidance F) (T : TemporalImageCore F A) (U : DatedDoubt F A T)
    (h fear good loss : F.M.Thing) (i : F.M.Idea) (t : F.M.Time) (r : TimeReference)
    (isFear : F.IsHopeOrFear A E D T U h fear i t r .sadness)
    (guided : J.movedToThisGoodBy h fear good t) (aim : J.doesThisGoodToAvoid h good loss t) :
    J.movedToThisGoodBy h fear good t ∧ J.doesThisGoodToAvoid h good loss t ∧
      ¬ M.reasonDirects h fear := by
  exact ⟨guided,aim,
    (F.noVirtueOrReasonInThisSadEffect A E D W M B S h fear t isFear.2.1).2.2⟩

variable (P : QualitativeParallelPower F) (I : QualitativeImageEffort F A P)
  (V : ImaginedFates F A E D P I) (Q : PracticalIntent F A P I)
  (G : ScopedAgencyLaws F.affect)

structure DirectPursuitConsequences (K : JudgmentTendencyLaws F A E D P I Q) where
  goodKnownThroughReason : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  pursuingGoodPreventsThisHarm : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  directlyPursues : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  indirectlyAvoids : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  recognizesTheGoodAsEnd :
    ∀ h d e t, goodKnownThroughReason h d e t → K.judgesGood h e t
  rationalDesireIsDirectedAtThisGood :
    ∀ h d e t, goodKnownThroughReason h d e t → K.seeksFromNature h e t →
      M.reasonDirects h d → directlyPursues h d e t
  consequentAvoidanceIsNotDirectMotive :
    ∀ h d e z t, directlyPursues h d e t → pursuingGoodPreventsThisHarm h e z t →
      indirectlyAvoids h d z t

include B V in
theorem IV63c (K : JudgmentTendencyLaws F A E D P I Q)
    (L : DirectPursuitConsequences F A E D W M P I Q K)
    (J : SameEndDesire F) (H : OwnPowerDesireLaws F A E W M G J)
    (h g b d e z : F.M.Thing) (i : F.M.Idea) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (seen : F.N.perceivesOccurrenceIdea h i) (cause : G.causedThroughIdea h i d)
    (ad : F.N.AdequateIdea i) (desire : E.Desire h d t)
    (good : L.goodKnownThroughReason h d e t) (side : L.pursuingGoodPreventsThisHarm h e z t) :
    L.directlyPursues h d e t ∧ L.indirectlyAvoids h d z t ∧
      ¬ DesireExceedsOwnPower F J h d e t := by
  have rational := (((F.asPracticalAgency G W M B).IV24FromIdea h d i human finite seen cause).mp ad).1
  have seeking := F.IV19Good A E D P I V Q K h g b e o t human finite hg own body affects unblocked
    (L.recognizesTheGoodAsEnd h d e t good)
  have directly := L.rationalDesireIsDirectedAtThisGood h d e t good seeking rational
  exact ⟨directly,L.consequentAvoidanceIsNotDirectMotive h d e z t directly side,
    F.IV61 A E W M B G J H h d e i t human finite seen cause ad desire⟩

include B in
/-- Only the same motive's claimed rational origin is needed.
Date and doubt identify the type of the motive; the exhaustion
of active affects uses its sadness, not an earlier aim. -/
theorem IV63FearCannotBeRationalOriginFromIII59
    (conclusion : ∀ h x t k, F.ImitatedFeeling A E D h x t k →
      F.affect.Acts h x → k = .joy ∨ k = .desire)
    (T : TemporalImageCore F A) (U : DatedDoubt F A T)
    (h f : F.M.Thing) (j : F.M.Idea) (t : F.M.Time) (r : TimeReference)
    (fear : F.IsHopeOrFear A E D T U h f j t r .sadness) :
    ¬ M.reasonDirects h f :=
  (F.noVirtueOrReasonFromIII59Conclusion A E D W M B conclusion h f t fear.2.1).2

end EthicaClosed.ThroughIIIEmbodied

#print axioms EthicaClosed.ThroughIIIEmbodied.IV63FearCannotBeRationalOriginFromIII59
