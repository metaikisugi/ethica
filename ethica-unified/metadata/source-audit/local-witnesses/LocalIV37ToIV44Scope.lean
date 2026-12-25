namespace EthicaOriginalLocal

inductive IV37Recipient where | self | neighbor | stranger
  deriving DecidableEq
def iv37CanShare (_ : IV37Recipient) : Prop := True
def iv37WantsRecipientToUnderstand (p : IV37Recipient) : Prop := p ≠ .stranger
theorem iv37SharedGoodAndOneRecipientDoNotGiveEveryRecipient :
    (∀ p, iv37CanShare p) ∧ iv37WantsRecipientToUnderstand .self ∧
    iv37WantsRecipientToUnderstand .neighbor ∧ ¬ iv37WantsRecipientToUnderstand .stranger :=
  ⟨fun _ => trivial,IV37Recipient.noConfusion,IV37Recipient.noConfusion,fun h => h rfl⟩

def iv37GodKnowledge (stage : Bool) : Nat := if stage then 2 else 1
def iv37DesireForOther (_ : Bool) : Nat := 1
theorem iv37MoreKnowledgeDoesNotNumericallyStrengthenEveryDesire :
    iv37GodKnowledge false < iv37GodKnowledge true ∧
    0 < iv37DesireForOther false ∧ iv37DesireForOther false = iv37DesireForOther true :=
  ⟨by decide,by decide,rfl⟩

def iv38Aptness (wide : Bool) : Nat := if wide then 2 else 1
def iv38Perception (wide : Bool) : Nat := if wide then 3 else 1
def iv38Understanding (_ : Bool) : Nat := 1
theorem iv38WiderPerceptionNeedNotIncreaseUnderstanding :
    iv38Aptness false < iv38Aptness true ∧ iv38Perception false < iv38Perception true ∧
    iv38Understanding false = iv38Understanding true :=
  ⟨by decide,by decide,rfl⟩

def iv39KeepsForm (intact : Bool) : Prop := intact = true
def iv39Capacity (_ : Bool) : Nat := 3
theorem iv39TheSameFormNeedNotGuaranteeGreaterAptness :
    iv39KeepsForm true ∧ ¬ iv39KeepsForm false ∧ iv39Capacity true = iv39Capacity false :=
  ⟨rfl,Bool.noConfusion,rfl⟩

inductive IV40Way where | rational | habit
  deriving DecidableEq
def iv40AgreesPractically (_ : IV40Way) : Prop := True
def iv40Reason (w : IV40Way) : Prop := w = .rational
theorem iv40AgreementByHabitNeedNotComeFromReason :
    (∀ w, iv40Reason w → iv40AgreesPractically w) ∧
    iv40AgreesPractically .habit ∧ ¬ iv40Reason .habit :=
  ⟨fun _ _ => trivial,trivial,IV40Way.noConfusion⟩

def iv41Power (after : Bool) : Nat := if after then 3 else 2
def iv41Breadth (after : Bool) : Nat := if after then 1 else 2
theorem iv41MorePowerNeedNotMeanGreaterBreadth :
    iv41Power false < iv41Power true ∧ iv41Breadth true < iv41Breadth false :=
  ⟨by decide,by decide⟩

theorem iv42EqualAdditiveImprovementCanChangeRatio :
    (2 : Nat) + 1 > 2 ∧ (1 : Nat) + 1 > 1 ∧
    (2 : Nat) * (1 + 1) ≠ (2 + 1) * 1 := by decide

inductive IV43CounterAffect where | weakPain | strongUnrelated
  deriving DecidableEq
def iv43Opposite (q : IV43CounterAffect) : Prop := q = .weakPain
def iv43Strength (q : IV43CounterAffect) : Nat := if q = .weakPain then 1 else 3
theorem iv43MorePowerAndSomeOppositionDoNotGiveStrongerOpposition :
    iv43Opposite .weakPain ∧ (2 : Nat) < iv43Strength .strongUnrelated ∧
    ¬ ∃ q, iv43Opposite q ∧ (2 : Nat) < iv43Strength q := by
  refine ⟨rfl,by decide,?_⟩
  rintro ⟨q,hq,hs⟩
  change q = IV43CounterAffect.weakPain at hq
  subst q
  exact Nat.not_lt_of_ge (by decide : iv43Strength .weakPain ≤ 2) hs

def iv44Affect (dominant : Bool) : Nat := if dominant then 3 else 1
def iv44Desire (_ : Bool) : Nat := 2
theorem iv44DominantAffectNeedNotYieldDominantDesire :
    iv44Affect false < iv44Affect true ∧ iv44Desire false = iv44Desire true :=
  ⟨by decide,rfl⟩
/-- The local causal comparison of III.37 may hold within one
    desire without ranking desires of different objects. -/
def iv44StrengthAt (mainDesire : Bool) (affect : Nat) : Nat :=
  affect + if mainDesire then 0 else 5

theorem iv44StrictWithinEachDesireNeedNotGiveBetweenDesireDominance :
    (∀ (d : Bool) (a b : Nat), a < b → iv44StrengthAt d a < iv44StrengthAt d b) ∧
    (1 : Nat) < 3 ∧ iv44StrengthAt true 3 < iv44StrengthAt false 1 := by
  refine ⟨?_,by decide,by decide⟩
  intro d a b h
  unfold iv44StrengthAt
  exact Nat.add_lt_add_right h _

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.iv37SharedGoodAndOneRecipientDoNotGiveEveryRecipient
#print axioms EthicaOriginalLocal.iv37MoreKnowledgeDoesNotNumericallyStrengthenEveryDesire
#print axioms EthicaOriginalLocal.iv38WiderPerceptionNeedNotIncreaseUnderstanding
#print axioms EthicaOriginalLocal.iv39TheSameFormNeedNotGuaranteeGreaterAptness
#print axioms EthicaOriginalLocal.iv40AgreementByHabitNeedNotComeFromReason
#print axioms EthicaOriginalLocal.iv41MorePowerNeedNotMeanGreaterBreadth
#print axioms EthicaOriginalLocal.iv42EqualAdditiveImprovementCanChangeRatio
#print axioms EthicaOriginalLocal.iv43MorePowerAndSomeOppositionDoNotGiveStrongerOpposition
#print axioms EthicaOriginalLocal.iv44DominantAffectNeedNotYieldDominantDesire

#print axioms EthicaOriginalLocal.iv44StrictWithinEachDesireNeedNotGiveBetweenDesireDominance
