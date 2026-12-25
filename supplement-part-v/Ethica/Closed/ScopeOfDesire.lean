import Ethica.Closed.ReasonForSameOperation

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)

structure LocalDesireScope where
  properPart : F.M.Thing → F.M.Thing → Prop
  outsideAffect : F.M.Thing → F.M.Thing → F.M.Time → Prop
  strengthens : F.M.Thing → F.M.Thing → F.M.Time → Prop
  weakens : F.M.Thing → F.M.Thing → F.M.Time → Prop
  prevails : F.M.Thing → F.M.Thing → F.M.Time → Prop
  preservesThisLocalState : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  desireFromThisAffect : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  takesPartUtilityIntoAccount : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop

def ConsidersWhole (J : LocalDesireScope F) (h b d : F.M.Thing) (t : F.M.Time) : Prop :=
  ∀ q, J.properPart q b → J.takesPartUtilityIntoAccount h d q t

structure PartPreservationLaws (J : LocalDesireScope F) where
  strengthenedPartKeepsItsState :
    ∀ h b p x t, J.properPart p b → F.conatus.tendsToPersist p →
      F.conatus.SameOperativeProfile p → J.outsideAffect x p t → J.strengthens x p t →
      J.prevails p b t → F.Felt A E D h x t .joy → J.preservesThisLocalState h p x t
  weakenedPartFixesDesireOnThisState :
    ∀ h b p x t, J.properPart p b → F.conatus.tendsToPersist p →
      F.conatus.SameOperativeProfile p → J.outsideAffect x p t → J.weakens x p t →
      J.prevails b p t → F.Felt A E D h x t .sadness → J.preservesThisLocalState h p x t
  localPreservationLeavesOtherUtilityOut :
    ∀ h b p x d t, F.N.directMindObject h b → J.properPart p b →
      J.preservesThisLocalState h p x t → J.desireFromThisAffect h d x t →
      E.Desire h d t → ∃ q, J.properPart q b ∧ q ≠ p ∧ ¬ J.takesPartUtilityIntoAccount h d q t

theorem IV60OmittedProperPart (J : LocalDesireScope F) (L : PartPreservationLaws F A E D J)
    (h b p x d : F.M.Thing) (t : F.M.Time) (finite : F.M.FiniteDeterminate p)
    (own : F.N.directMindObject h b) (proper : J.properPart p b)
    (external : J.outsideAffect x p t)
    (fromEffect : J.desireFromThisAffect h d x t) (desire : E.Desire h d t)
    (casesOfPart : (J.strengthens x p t ∧ J.prevails p b t ∧ F.Felt A E D h x t .joy) ∨
      (J.weakens x p t ∧ J.prevails b p t ∧ F.Felt A E D h x t .sadness)) :
    J.preservesThisLocalState h p x t ∧
      ∃ q, J.properPart q b ∧ q ≠ p ∧ ¬ J.takesPartUtilityIntoAccount h d q t := by
  have persists := F.persistence.III06 p finite
  have ownPower := (F.persistence.III07 p finite).1
  have localState : J.preservesThisLocalState h p x t := by
    rcases casesOfPart with ⟨gain,dom,joy⟩ | ⟨loss,dom,sad⟩
    · exact L.strengthenedPartKeepsItsState h b p x t proper persists ownPower external gain dom joy
    · exact L.weakenedPartFixesDesireOnThisState h b p x t proper persists ownPower external loss dom sad
  exact ⟨localState,L.localPreservationLeavesOtherUtilityOut h b p x d t own proper localState fromEffect desire⟩

theorem IV60 (J : LocalDesireScope F) (L : PartPreservationLaws F A E D J)
    (h b p x d : F.M.Thing) (t : F.M.Time) (finite : F.M.FiniteDeterminate p)
    (own : F.N.directMindObject h b) (proper : J.properPart p b)
    (external : J.outsideAffect x p t)
    (fromEffect : J.desireFromThisAffect h d x t) (desire : E.Desire h d t)
    (casesOfPart : (J.strengthens x p t ∧ J.prevails p b t ∧ F.Felt A E D h x t .joy) ∨
      (J.weakens x p t ∧ J.prevails b p t ∧ F.Felt A E D h x t .sadness)) :
    J.preservesThisLocalState h p x t ∧ ¬ ConsidersWhole F J h b d t := by
  obtain ⟨localState,q,other,_,omitted⟩ :=
    F.IV60OmittedProperPart A E D J L h b p x d t finite own proper external fromEffect desire casesOfPart
  exact ⟨localState,fun whole => omitted (whole q other)⟩

variable (W : EthicaPartIV.Vocabulary F.affect) (M : PracticalEssence W F.conatus)
  (B : PracticalBridges W F.conatus M) (G : ScopedAgencyLaws F.affect)
local notation "Z" => F.asPracticalAgency G W M B

structure SameEndDesire where
  seeksOperationFor : F.M.Thing → F.M.Thing → F.M.Operation → F.M.Thing → F.M.Time → Prop
  executableFromOwnPower : F.M.Thing → F.M.Operation → F.M.Thing → Prop
  operationAsEffect : F.M.Thing → F.M.Operation → F.M.Thing → F.M.Thing → Prop

def DesireExceedsOwnPower (J : SameEndDesire F) (h d z : F.M.Thing) (t : F.M.Time) : Prop :=
  ∃ o, J.seeksOperationFor h d o z t ∧ ¬ J.executableFromOwnPower h o z

structure OwnPowerDesireLaws (J : SameEndDesire F) where
  sameAdequateDesireUsesEffectsOfOwnEssence :
    ∀ h d z i t o, E.Desire h d t → G.causedThroughIdea h i d →
      F.N.AdequateIdea i → M.reasonDirects h d → J.seeksOperationFor h d o z t →
      ∃ e, J.operationAsEffect h o z e ∧ F.conatus.effectOfActualEssence h e
  sameConatusEffectEnablesThisOperation :
    ∀ h o z e, J.operationAsEffect h o z e → F.conatus.effectOfPersistence h e →
      J.executableFromOwnPower h o z

include B in
theorem IV61ExecutableForNamedAdequateDesire (J : SameEndDesire F) (L : OwnPowerDesireLaws F A E W M G J)
    (h d z : F.M.Thing) (i : F.M.Idea) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (seen : F.N.perceivesOccurrenceIdea h i)
    (cause : G.causedThroughIdea h i d) (ad : F.N.AdequateIdea i) (desire : E.Desire h d t)
    (o : F.M.Operation) (goal : J.seeksOperationFor h d o z t) :
    J.executableFromOwnPower h o z := by
  have reason := (((Z).IV24FromIdea h d i human finite seen cause).mp ad).1
  have same := (F.persistence.III07 h finite).1
  obtain ⟨e,op,ess⟩ := L.sameAdequateDesireUsesEffectsOfOwnEssence h d z i t o desire cause ad reason goal
  exact L.sameConatusEffectEnablesThisOperation h o z e op ((same e).mp ess)

include B in
theorem IV61 (J : SameEndDesire F) (L : OwnPowerDesireLaws F A E W M G J)
    (h d z : F.M.Thing) (i : F.M.Idea) (t : F.M.Time) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (seen : F.N.perceivesOccurrenceIdea h i)
    (cause : G.causedThroughIdea h i d) (ad : F.N.AdequateIdea i) (desire : E.Desire h d t) :
    ¬ DesireExceedsOwnPower F J h d z t := by
  rintro ⟨o,goal,unavailable⟩
  exact unavailable (F.IV61ExecutableForNamedAdequateDesire A E W M B G J L h d z i t
    human finite seen cause ad desire o goal)

end EthicaClosed.ThroughIIIEmbodied
