import Ethica.PartIII.Strength

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W}
variable {J : ImaginationVocabulary Q} {E : AffectiveRecall J}
variable {D : AssociatedPower E}

def reversalIntensity (S : MotivationScale) (externalCause priorLove : Nat) : Nat :=
  externalCause + S.desireScale .love priorLove

/-- Matched external cause. The extra term represents thwarted prior efforts,
    not a change in the shared external cause or a residual positive affection. -/
theorem III38 (S : MotivationScale) (cause old young : Nat) (increase : old < young) :
    reversalIntensity S cause old < reversalIntensity S cause young :=
  Nat.add_lt_add_left (III37 S .love old young increase) cause

theorem III38AboveNoLoveBaseline (S : MotivationScale) (cause old : Nat)
    (zero : S.desireScale .love 0 = 0) (loved : 0 < old) :
    cause < reversalIntensity S cause old := by
  have stronger := III38 S cause 0 old loved
  simpa [reversalIntensity,zero] using stronger

theorem moreObstructedEffortsNeedNotRaiseTotalWhenAggregationSaturates :
    ∃ f : Nat → Nat → Nat, f 0 0 < f 0 1 ∧ f 1 0 = f 1 2 :=
  ⟨fun direct extra => min (direct + extra) 1,by decide,by decide⟩

inductive PreferenceDirection | pursue | withhold

def compete (pursuit withholding : Nat) : PreferenceDirection :=
  if withholding > pursuit then .withhold else .pursue

/-- Compares the two impulses only after a feasible alternative is represented.
    This is a claim about the ordering of intentions, not performance. -/
theorem III39 (S : MotivationScale) (src : MotivationSource) (current expected : Nat)
    (more : current < expected) :
    compete (S.desireScale src current) (S.desireScale src expected) = .withhold := by
  simp [compete,III37 S src current expected more]

theorem III39WithoutStrongerInhibition (p q : Nat) (noMore : q ≤ p) :
    compete p q = .pursue := by simp [compete, Nat.not_lt.mpr noMore]

structure AttributedReciprocity {R : AffectionContent W} (K : ImitationBridges D R) where
  imaginesDirectedLove : M.Thing → M.Thing → M.Time → Prop
  imaginesDirectedHate : M.Thing → M.Thing → M.Time → Prop
  believesOwnCause : M.Thing → M.Thing → M.Time → Prop
  soleAlternativeCause : M.Thing → M.Thing → M.Time → Prop
  b40OwnInnocenceLeavesOtherAsCause :
    ∀ h e t, ¬ believesOwnCause h e t → soleAlternativeCause h e t →
      ∀ x, E.experienced h x t → E.attributesExternally h e x t
  b40ImageOfDirectedHateTriggersGrief :
    ∀ h e t, K.noPriorAffectToward h e t → imaginesDirectedHate h e t → ∃ x, D.Harm h x t
  b41ImageOfDirectedLoveTriggersJoy :
    ∀ h e t, K.noPriorAffectToward h e t → imaginesDirectedLove h e t → ∃ x, D.Benefit h x t

namespace AttributedReciprocity
variable {R : AffectionContent W} {K : ImitationBridges D R}
variable (U : AttributedReciprocity K)

theorem III40 (h e : M.Thing) (t : M.Time) (neutral : K.noPriorAffectToward h e t)
    (image : U.imaginesDirectedHate h e t) (notOwn : ¬ U.believesOwnCause h e t)
    (remaining : U.soleAlternativeCause h e t) : D.Hates h e t := by
  obtain ⟨x,grief⟩ := U.b40ImageOfDirectedHateTriggersGrief h e t neutral image
  exact ⟨x,grief,U.b40OwnInnocenceLeavesOtherAsCause h e t notOwn remaining x grief.1⟩

theorem III41 (h e : M.Thing) (t : M.Time) (neutral : K.noPriorAffectToward h e t)
    (image : U.imaginesDirectedLove h e t) (notOwn : ¬ U.believesOwnCause h e t)
    (remaining : U.soleAlternativeCause h e t) : D.Loves h e t := by
  obtain ⟨x,joy⟩ := U.b41ImageOfDirectedLoveTriggersJoy h e t neutral image
  exact ⟨x,joy,U.b40OwnInnocenceLeavesOtherAsCause h e t notOwn remaining x joy.1⟩

/-- Neutrality is checked within the imitation route, not against every
    concurrent affect. This condition must not mean global affectlessness. -/
theorem III40c1 (h e : M.Thing) (t : M.Time) (neutral : K.noPriorAffectToward h e t)
    (image : U.imaginesDirectedHate h e t) (notOwn : ¬ U.believesOwnCause h e t)
    (remaining : U.soleAlternativeCause h e t) (existing : D.Loves h e t) :
    D.Loves h e t ∧ D.Hates h e t :=
  ⟨existing,U.III40 h e t neutral image notOwn remaining⟩

theorem III41c (h e : M.Thing) (t : M.Time) (neutral : K.noPriorAffectToward h e t)
    (image : U.imaginesDirectedLove h e t) (notOwn : ¬ U.believesOwnCause h e t)
    (remaining : U.soleAlternativeCause h e t) (existing : D.Hates h e t) :
    D.Loves h e t ∧ D.Hates h e t :=
  ⟨U.III41 h e t neutral image notOwn remaining,existing⟩
end AttributedReciprocity

theorem notMyCauseDoesNotSelectThatCause :
    ∃ self other third : Prop, ¬ self ∧ ¬ other ∧ third :=
  ⟨False,False,True,id,id,trivial⟩
end EthicaPartIII
#print axioms EthicaPartIII.III38
#print axioms EthicaPartIII.III39
#print axioms EthicaPartIII.AttributedReciprocity.III40
#print axioms EthicaPartIII.AttributedReciprocity.III41
