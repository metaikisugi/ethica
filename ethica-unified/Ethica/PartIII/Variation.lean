import Ethica.PartIII.Conflict

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W}
variable {J : ImaginationVocabulary Q} {E : AffectiveRecall J} {D : AssociatedPower E}
variable {V : PreservationImages D}

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E} {V : PreservationImages D}
variable (R : AffectionContent W) (K : ImitationBridges D R) (B : SocialBridges V)

theorem III47 (L : InteractionLaws W)
    (h b e y x : S.val.val.Thing) (i : S.val.val.Idea) (o : S.val.val.Operation)
    (t : S.val.val.Time) (m : Nat) (db : T.val.val.directMindObject h b)
    (hate : D.Hates h e t) (harmImage : B.imaginesHarm h e x m t)
    (similar : K.similarBodies b e) (imitationScope : K.noPriorAffectToward h e t)
    (joint : W.jointlyDeterminesEffect b e o) (repr : T.val.val.occurrenceRepresentedBy i b o)
    (seen : T.val.val.perceivesOccurrenceIdea h i) (image : J.presentsAsHere h e i t)
    (has : K.imagePresentsAffect h i e y t) (felt : D.Harm e y t) :
    D.Benefit h x t ∧ ∃ z, D.Harm h z t ∧ x ≠ z := by
  have positive := (SocialBridges.III23 V B h e x m t hate).1 harmImage
  obtain ⟨z,_,negative⟩ := III27 S T R K L h b e y i o t .sadness db similar imitationScope joint repr seen image has felt
  change D.Harm h z t at negative
  refine ⟨positive,z,negative,?_⟩
  intro eq
  have p := positive.2
  have n := negative.2
  rw [eq] at p
  omega

end Extended

def WeightedAttribution (magnitude attributedShare : Nat) : Nat :=
  magnitude * attributedShare

/-- A fixed affect can remain while its attribution to a given target drops. -/
theorem III48 (magnitude full reduced : Nat) (positive : 0 < magnitude) (reassigned : reduced < full) :
    WeightedAttribution magnitude 0 = 0 ∧
    WeightedAttribution magnitude reduced < WeightedAttribution magnitude full :=
  ⟨Nat.mul_zero magnitude,Nat.mul_lt_mul_of_pos_left reassigned positive⟩

theorem noLoveTowardTargetWhenNoAffectAttributed (h target : M.Thing) (t : M.Time)
    (noAttribution : ∀ y, ¬ E.attributesExternally h target y t) :
    ¬ D.Loves h target t ∧ ¬ D.Hates h target t :=
  ⟨fun ⟨y,_,cause⟩ => noAttribution y cause,fun ⟨y,_,cause⟩ => noAttribution y cause⟩

/-- 'Free' and 'necessary' are imagined explanatory roles here. A
    conceptually independent bearer need not be the only attributed cause. -/
theorem III49 (equalAffect freeShare necessaryShare : Nat) (positive : 0 < equalAffect)
    (sourceAllocation : necessaryShare < freeShare) :
    WeightedAttribution equalAffect necessaryShare < WeightedAttribution equalAffect freeShare :=
  (III48 equalAffect freeShare necessaryShare positive sourceAllocation).2

theorem independentConceptNeedNotReceiveMoreCredit :
    ∃ independent : Bool → Prop, ∃ share : Bool → Nat,
      independent false ∧ ¬ independent true ∧ share false ≤ share true :=
  ⟨fun b => b = false,fun _ => 1,rfl,Bool.noConfusion,Nat.le_refl 1⟩

theorem III50 (A : TemporalAffectBridges D) (h event cue : M.Thing)
    (t : M.Time) (r : TimeReference) (notPresent : r ≠ .present)
    (dates : A.timeImage h event t r) (doubt : A.doubt h event t)
    (indirect : D.AccidentallyElicits h cue (A.affect h event t r) t) :
    (D.Benefit h (A.affect h event t r) t →
      A.Hope h event t r ∧ D.AccidentallyElicits h cue (A.affect h event t r) t) ∧
    (D.Harm h (A.affect h event t r) t →
      A.Fear h event t r ∧ D.AccidentallyElicits h cue (A.affect h event t r) t) :=
  ⟨fun joy => ⟨⟨notPresent,dates,doubt,joy⟩,indirect⟩,
   fun sad => ⟨⟨notPresent,dates,doubt,sad⟩,indirect⟩⟩

structure InteractionVariation (M : EthicaPartI) where
  bodilyState : M.Thing → M.Time → M.Thing
  affectFor : M.Thing → M.Thing → Int -- fixed external object, bodily state

namespace InteractionVariation
variable (A : InteractionVariation M)

def response (h object : M.Thing) (t : M.Time) : Int :=
  A.affectFor object (A.bodilyState h t)

theorem III51 (h k object : M.Thing) (s t : M.Time)
    (distinctPeople : h ≠ k) (distinctTimes : s ≠ t)
    (cross : A.bodilyState h s ≠ A.bodilyState k s)
    (within : A.bodilyState h s ≠ A.bodilyState h t)
    (crossSensitive : A.response h object s = A.response k object s → A.bodilyState h s = A.bodilyState k s)
    (withinSensitive : A.response h object s = A.response h object t → A.bodilyState h s = A.bodilyState h t) :
    (h ≠ k ∧ A.response h object s ≠ A.response k object s) ∧
    (s ≠ t ∧ A.response h object s ≠ A.response h object t) :=
  ⟨⟨distinctPeople,fun eq => cross (crossSensitive eq)⟩,⟨distinctTimes,fun eq => within (withinSensitive eq)⟩⟩
end InteractionVariation

theorem concreteDifferentPeopleAndTimesFixedObject :
    ∃ state : Bool → Bool → Bool, ∃ response : Unit → Bool → Int,
      response () (state false false) ≠ response () (state true false) ∧
      response () (state false false) ≠ response () (state false true) :=
  ⟨Bool.xor,fun _ s => if s then 1 else -1,by decide,by decide⟩
end EthicaPartIII
#print axioms EthicaPartIII.Extended.III47
#print axioms EthicaPartIII.III48
#print axioms EthicaPartIII.III49
#print axioms EthicaPartIII.III50
#print axioms EthicaPartIII.InteractionVariation.III51
