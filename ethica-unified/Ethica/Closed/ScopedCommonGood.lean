import Ethica.Closed.ScopedDivineEncounter

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII

variable (F : ThroughIIConstitution)

/-- Rank cognitive candidates by the objects they disclose. The
ordering below is an explicit comparison rule for this restricted
domain, not a ranking of all goods or of experienced enjoyment. -/
def cognitiveCandidate (h : F.M.Thing) (i : F.M.Idea) : Prop :=
  F.N.perceivesOccurrenceIdea h i ∧ F.M.Exists (F.N.ideaMode i) ∧ F.N.AdequateIdea i

def cognitiveAtMost (i j : F.M.Idea) : Prop :=
  F.M.Substance (F.M.TargetBearer (F.M.ideatum i)) →
  F.M.Substance (F.M.TargetBearer (F.M.ideatum j))

structure ScopedCommonGoodLaws
    {Q : EssenceInvolvementBridges F.N} {C : F.ScopedEncounterContent}
    (D : F.ScopedFeatureProjection Q C) where
  comprehensiveDisclosesDivineObject :
    ∀ g i, F.M.God g → F.N.comprehensiveIdeaOf i g → F.M.ideatum i = .existence g
  /-- The idea of the highest object need not be the numerical
  token in which the common feature was apprehended. -/
  accessToDivineObjectFromFeature :
    ∀ h g k i, F.M.God g → F.N.human h →
      D.reflectsFeature k (D.divineFeature g) → F.N.perceivesOccurrenceIdea h k → F.N.AdequateIdea k →
      F.N.comprehensiveIdeaOf i g → F.M.Exists (F.N.ideaMode i) → F.M.ideatum i = .existence g →
      F.N.perceivesOccurrenceIdea h i ∧ F.N.AdequateIdea i

/-- A common cognitive maximum follows only in the specified
comparison. Both participants achieve simultaneous access; they
need not have exactly the same other candidates. -/
theorem IV36FromScopedCommonFeature (Q : EssenceInvolvementBridges F.N)
    (C : F.ScopedEncounterContent) (D : F.ScopedDivineFeatureLaws Q C)
    (R : F.ScopedCommonGoodLaws D.toScopedFeatureProjection)
    (g : F.M.Thing) (god : F.M.God g) :
    ∃ i, F.M.ideatum i = .existence g ∧
      ∀ h, F.N.human h → F.M.Exists h →
        F.cognitiveCandidate h i ∧ ∀ q, F.cognitiveCandidate h q → F.cognitiveAtMost q i := by
  obtain ⟨i,whole,necessary,_⟩ := F.toThroughII.II03 g god
  have ac := F.I.property.b13ActualCaseAdmissible
  have actual : F.M.Exists (F.N.ideaMode i) := necessary _ ac
  have tag := R.comprehensiveDisclosesDivineObject g i god whole
  refine ⟨i,tag,fun h person existsH => ?_⟩
  obtain ⟨_,_,_,_,_,seed,_,_,_,_,_,_,_,_,feature,seen,adequate⟩ :=
    F.II47ThroughScopedEncounter Q C D h g person existsH god
  have ⟨rootSeen,rootAdequate⟩ := R.accessToDivineObjectFromFeature h g seed i god person
    feature seen adequate whole actual tag
  refine ⟨⟨rootSeen,actual,rootAdequate⟩,fun _ _ _ => ?_⟩
  change F.M.Substance (F.M.TargetBearer (F.M.ideatum i))
  rw [tag]
  exact god.1

def cognitiveGreatest (h : F.M.Thing) (i : F.M.Idea) : Prop :=
  F.cognitiveCandidate h i ∧
  ∀ j, F.cognitiveCandidate h j → F.cognitiveAtMost j i

/-- In the specified two-level comparison, a greatest admissible
idea must itself disclose a substantial bearer, if an admissible
substance-targeted comparator already exists. -/
theorem IV36GreatestIffSubstantialBearer
    (h : F.M.Thing) (i witness : F.M.Idea)
    (rankWitness : F.cognitiveCandidate h witness)
    (subWitness : F.M.Substance (F.M.TargetBearer (F.M.ideatum witness))) :
    F.cognitiveGreatest h i ↔
      F.cognitiveCandidate h i ∧ F.M.Substance (F.M.TargetBearer (F.M.ideatum i)) :=
  ⟨fun top => ⟨top.1,top.2 witness rankWitness subWitness⟩,
   fun ⟨candidate,sub⟩ => ⟨candidate,fun _ _ _ => sub⟩⟩

/-- The sole substantial bearer follows via Part I, but the
idea's grammatical target (e.g. existence or essence) is not
identified by this comparison. -/
theorem IV36GreatestIffDivineBearer
    (h g : F.M.Thing) (i witness : F.M.Idea)
    (god : F.M.God g) (rankWitness : F.cognitiveCandidate h witness)
    (targetWitness : F.M.TargetBearer (F.M.ideatum witness) = g) :
    F.cognitiveGreatest h i ↔
      F.cognitiveCandidate h i ∧ F.M.TargetBearer (F.M.ideatum i) = g := by
  have cmp := F.IV36GreatestIffSubstantialBearer h i witness rankWitness (targetWitness.symm ▸ god.1)
  obtain ⟨d,_,_,unique⟩ := EthicaPartI.Extended.I14c1 F.I
  have existsSub (s : F.M.Thing) (sub : F.M.Substance s) : F.M.Exists s :=
    F.I.property.b08SubstantialEssenceIsActual s sub (EthicaPartI.Extended.I07 F.I s sub)
  constructor
  · intro top
    obtain ⟨candidate,sub⟩ := cmp.mp top
    exact ⟨candidate,(unique _ (existsSub _ sub) sub).trans (unique g (existsSub g god.1) god.1).symm⟩
  · rintro ⟨candidate,same⟩
    exact cmp.mpr ⟨candidate,same.symm ▸ god.1⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.IV36FromScopedCommonFeature
