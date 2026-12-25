namespace EthicaOriginalLocal

theorem v21BodyAsConditionOfActualMemoryAndImagination
    (remember imagines bodilyTrace actualModification durableBody : Prop)
    (memory : remember → bodilyTrace) (imagination : imagines → actualModification)
    (traceIsActual : bodilyTrace → actualModification)
    (actualRequiresDuration : actualModification → durableBody) :
    (remember → durableBody) ∧ (imagines → durableBody) :=
  ⟨fun h => actualRequiresDuration (traceIsActual (memory h)),
   fun h => actualRequiresDuration (imagination h)⟩

theorem v22FormalCausalGroundAndDivineIdea
    {B I : Type} (humanBody : B → Prop) (divineGround eternalScope : B → Prop)
    (representsInGod : I → B → Prop)
    (i25 : ∀ b, humanBody b → divineGround b)
    (i16AtThisEssence : ∀ b, divineGround b → eternalScope b)
    (ii3AtSameEssence : ∀ b, eternalScope b → ∃ i, representsInGod i b) :
    ∀ b, humanBody b → ∃ i, representsInGod i b :=
  fun b h => ii3AtSameEssence b (i16AtThisEssence b (i25 b h))

inductive V23Idea where | actualBody | eternalEssence
  deriving DecidableEq
def v23DivineIdea (_ : V23Idea) : Prop := True
def v23InMindEssence (i : V23Idea) : Prop := i = .actualBody
theorem v23EternalRepresentationNeedNotConstituteThisMind :
    v23DivineIdea .eternalEssence ∧ v23InMindEssence .actualBody ∧
    ¬ v23InMindEssence .eternalEssence :=
  ⟨trivial,rfl,V23Idea.noConfusion⟩

def v24Count (more : Bool) : Nat := if more then 2 else 1
def v24GodExtent (_ : Bool) : Nat := 1
theorem v24PluralModeKnowledgeCanUseExactlyTheSameDivineContent :
    v24Count false < v24Count true ∧ v24GodExtent false = v24GodExtent true :=
  ⟨by decide,rfl⟩

inductive V25Route where | second | third
  deriving DecidableEq
def v25HighestObject (_ : V25Route) : Prop := True
def v25ModeDegree (r : V25Route) : Nat := if r = .second then 2 else 1
theorem v25SameHighestObjectNeedNotRankTheWaysItIsKnown :
    v25HighestObject .second ∧ v25HighestObject .third ∧
    v25ModeDegree .third < v25ModeDegree .second :=
  ⟨trivial,trivial,by decide⟩

def v26Capability (b : Bool) : Nat := if b then 2 else 1
def v26Pursuit (_ : Bool) : Nat := 1
theorem v26GreaterAptitudeNeedNotIncreaseActualDesire :
    v26Capability false < v26Capability true ∧ v26Pursuit false = v26Pursuit true :=
  ⟨by decide,rfl⟩

def v27PerfectionGain (high : Bool) : Nat := if high then 2 else 1
def v27Joy (_ : Bool) : Nat := 1
theorem v27GreaterPerfectionGainNeedNotRaiseSelfSatisfaction :
    v27PerfectionGain false < v27PerfectionGain true ∧
    v27Joy false = v27Joy true :=
  ⟨by decide,rfl⟩

def v27Initial (reachesHighest : Bool) : Nat := if reachesHighest then 9 else 1
def v27Final (reachesHighest : Bool) : Nat := if reachesHighest then 10 else 4
def v27TransitionJoy (reachesHighest : Bool) : Nat :=
  v27Final reachesHighest - v27Initial reachesHighest

theorem v27HigherEndPointNeedNotYieldGreaterTransition :
    v27Final false < v27Final true ∧
    v27Initial true < v27Final true ∧ v27Initial false < v27Final false ∧
    v27TransitionJoy true < v27TransitionJoy false := by decide

inductive V28Input where | imagination | adequateReason
  deriving DecidableEq
def v28EntailsAdequate (x : V28Input) : Prop := x = .adequateReason
def v28MotivatesSeeking (_ : V28Input) : Prop := True
theorem v28EpistemicNonEntailmentDoesNotExcludeAMotivatingOccasion :
    ¬ v28EntailsAdequate .imagination ∧ v28MotivatesSeeking .imagination ∧
    v28EntailsAdequate .adequateReason :=
  ⟨V28Input.noConfusion,trivial,rfl⟩

inductive V29Basis where | duration | bodyEssence | independentCommonNotion
  deriving DecidableEq
def v29Timeless (b : V29Basis) : Prop := b ≠ .duration
theorem v29ExcludingDurationDoesNotProveExhaustivenessOfTwoSources :
    ¬ v29Timeless .duration ∧ v29Timeless .bodyEssence ∧
    v29Timeless .independentCommonNotion :=
  ⟨fun h => h rfl,V29Basis.noConfusion,V29Basis.noConfusion⟩

def v30ThroughGod (_ : Bool) : Prop := True
def v30RecognizesOwnDependence (b : Bool) : Prop := b = true
theorem v30DependenceDoesNotByItselfGiveRecognitionOfDependence :
    v30ThroughGod false ∧ ¬ v30RecognizesOwnDependence false ∧
    v30RecognizesOwnDependence true :=
  ⟨trivial,Bool.noConfusion,rfl⟩

def v31Capable (_ : Bool) : Prop := True
def v31OperatesAsActualFormalCause (b : Bool) : Prop := b = true
theorem v31CapacityDoesNotItselfRealizeAnActOfFormalCausation :
    v31Capable false ∧ ¬ v31OperatesAsActualFormalCause false ∧
    v31OperatesAsActualFormalCause true :=
  ⟨trivial,Bool.noConfusion,rfl⟩

inductive V32Episode where | culminating | particular
  deriving DecidableEq
def v32ThirdKnowledge (_ : V32Episode) : Prop := True
def v32JoyAt (x : V32Episode) : Prop := x = .culminating
theorem v32ExistenceOfSatisfactionDoesNotDistributeToEveryExercise :
    (∀ x, v32ThirdKnowledge x) ∧ (∃ x, v32ThirdKnowledge x ∧ v32JoyAt x) ∧
    ¬ v32JoyAt .particular :=
  ⟨fun _ => trivial,⟨.culminating,trivial,rfl⟩,V32Episode.noConfusion⟩
end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v21BodyAsConditionOfActualMemoryAndImagination
#print axioms EthicaOriginalLocal.v22FormalCausalGroundAndDivineIdea
#print axioms EthicaOriginalLocal.v23EternalRepresentationNeedNotConstituteThisMind
#print axioms EthicaOriginalLocal.v24PluralModeKnowledgeCanUseExactlyTheSameDivineContent
#print axioms EthicaOriginalLocal.v25SameHighestObjectNeedNotRankTheWaysItIsKnown
#print axioms EthicaOriginalLocal.v26GreaterAptitudeNeedNotIncreaseActualDesire
#print axioms EthicaOriginalLocal.v27GreaterPerfectionGainNeedNotRaiseSelfSatisfaction
#print axioms EthicaOriginalLocal.v28EpistemicNonEntailmentDoesNotExcludeAMotivatingOccasion
#print axioms EthicaOriginalLocal.v29ExcludingDurationDoesNotProveExhaustivenessOfTwoSources
#print axioms EthicaOriginalLocal.v30DependenceDoesNotByItselfGiveRecognitionOfDependence
#print axioms EthicaOriginalLocal.v31CapacityDoesNotItselfRealizeAnActOfFormalCausation
#print axioms EthicaOriginalLocal.v32ExistenceOfSatisfactionDoesNotDistributeToEveryExercise

#print axioms EthicaOriginalLocal.v27HigherEndPointNeedNotYieldGreaterTransition
