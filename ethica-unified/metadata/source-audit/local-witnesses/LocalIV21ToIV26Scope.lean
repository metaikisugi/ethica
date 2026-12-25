namespace EthicaOriginalLocal

inductive IV21Goal where | happiness | continuingLife
  deriving DecidableEq
def iv21Wants (a : IV21Goal) : Prop := a = .happiness
def iv21Requires (a b : IV21Goal) : Prop := a = .happiness ∧ b = .continuingLife
theorem iv21WantingAnEndDoesNotNecessarilyRepresentItsPrerequisite :
    iv21Requires .happiness .continuingLife ∧
    iv21Wants .happiness ∧ ¬ iv21Wants .continuingLife :=
  ⟨⟨rfl,rfl⟩,rfl,IV21Goal.noConfusion⟩

theorem iv22NoPriorVirtueUnderTheSamePriority
    {A : Type} (essence striving : A) (prior : A → A → Prop) (virtue : A → Prop)
    (identifies : striving = essence) (law : ∀ x, virtue x → x = essence)
    (irreflexive : ∀ x, ¬ prior x x) :
    ¬ ∃ x, virtue x ∧ prior x striving := by
  rintro ⟨x,hx,hp⟩
  rw [law x hx,identifies] at hp
  exact irreflexive essence hp

theorem iv23VirtueAtTheAspectThatIsDetermining
    (understands inadequate active virtuous : Prop)
    (understandsActs : understands → active)
    (inadequatePassive : inadequate → ¬ active)
    (definition8 : virtuous ↔ active) :
    (understands → virtuous) ∧ (inadequate → ¬ virtuous) :=
  ⟨fun h => definition8.mpr (understandsActs h),
   fun h v => inadequatePassive h (definition8.mp v)⟩

theorem iv24RationalActivityGivesVirtueWhenTheSameNaturalLawIsAtIssue
    (active rational virtuous : Prop)
    (iii3 : active ↔ rational) (definition8 : virtuous ↔ active) :
    virtuous ↔ rational := definition8.trans iii3

inductive IV25Ground where | ownEssence | externalEnd
  deriving DecidableEq
def iv25ConstitutesStriving (x : IV25Ground) : Prop := x = .ownEssence
def iv25IntendedPurpose (x : IV25Ground) : Prop := x = .externalEnd
theorem iv25ConstitutiveGroundDoesNotExcludeASeparateIntendedPurpose :
    iv25ConstitutesStriving .ownEssence ∧
    (∀ x, iv25ConstitutesStriving x → x = .ownEssence) ∧
    iv25IntendedPurpose .externalEnd ∧ ¬ iv25ConstitutesStriving .externalEnd :=
  ⟨rfl,fun _ h => h,rfl,IV25Ground.noConfusion⟩

theorem iv26InstrumentalUsefulnessForTheSameRationalEnd
    (rationalGoal understands : Prop) (judgesUseful helps : Prop)
    (rationalEnd : rationalGoal → understands)
    (atThisEnd : understands → judgesUseful → helps) :
    rationalGoal → judgesUseful → helps :=
  fun hr hu => atThisEnd (rationalEnd hr) hu
inductive IV26Aim where | understanding | bodilyMaintenance
  deriving DecidableEq
def iv26RationallyUseful (_ : IV26Aim) : Prop := True
def iv26AssistsUnderstanding (x : IV26Aim) : Prop := x = .understanding
def iv26ExternalUltimateEnd (_ : IV26Aim) : Prop := False

theorem iv26NoExternalUltimateEndDoesNotMakeEveryMeansAidUnderstanding :
    (∀ e, ¬ iv26ExternalUltimateEnd e) ∧
    iv26RationallyUseful .understanding ∧ iv26AssistsUnderstanding .understanding ∧
    iv26RationallyUseful .bodilyMaintenance ∧
    ¬ iv26AssistsUnderstanding .bodilyMaintenance :=
  ⟨fun _ h => h,trivial,rfl,trivial,IV26Aim.noConfusion⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iv21WantingAnEndDoesNotNecessarilyRepresentItsPrerequisite
#print axioms EthicaOriginalLocal.iv22NoPriorVirtueUnderTheSamePriority
#print axioms EthicaOriginalLocal.iv23VirtueAtTheAspectThatIsDetermining
#print axioms EthicaOriginalLocal.iv24RationalActivityGivesVirtueWhenTheSameNaturalLawIsAtIssue
#print axioms EthicaOriginalLocal.iv25ConstitutiveGroundDoesNotExcludeASeparateIntendedPurpose
#print axioms EthicaOriginalLocal.iv26InstrumentalUsefulnessForTheSameRationalEnd

#print axioms EthicaOriginalLocal.iv26NoExternalUltimateEndDoesNotMakeEveryMeansAidUnderstanding
