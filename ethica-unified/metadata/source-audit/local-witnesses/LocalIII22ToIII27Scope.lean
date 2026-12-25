namespace EthicaOriginalLocal

inductive III22Polarity where
  | joy | sadness
  deriving DecidableEq

def iii22Opposite : III22Polarity → III22Polarity
  | .joy => .sadness
  | .sadness => .joy

/-- Orient at a specified external cause only when the agent actually
    represents that very cause alongside the transferred feeling. -/
theorem iii22III24AttributedPolarityGivesOrientation
    {Mind Object Time : Type} (felt : Mind → III22Polarity → Time → Prop)
    (representedAsCause : Mind → Object → III22Polarity → Time → Prop)
    (h : Mind) (cause : Object) (a : III22Polarity) (t : Time)
    (feel : felt h a t) (attr : representedAsCause h cause a t) :
    felt h a t ∧ representedAsCause h cause a t := ⟨feel,attr⟩

def iii23OpposedResponse (otherForce : Nat) : Nat := 3 - otherForce

theorem iii23OppositeDirectionNeedNotPreserveForce :
    (1 : Nat) < 2 ∧ 0 < iii23OpposedResponse 1 ∧
    0 < iii23OpposedResponse 2 ∧ iii23OpposedResponse 2 < iii23OpposedResponse 1 := by
  decide

inductive III25Target where
  | oneself | beloved | disliked
  deriving DecidableEq

def iii25FavorableImage (z : III25Target) : Prop := z = .oneself ∨ z = .beloved
def iii25UnfavorableImage (z : III25Target) : Prop := z = .disliked
def iii25AssertsOf (_ : III25Target) : Prop := False

/-- Only a wider/reflective endorsement is tested here. If affirmation
    is precisely imaginatively presenting the trait, the reversal
    has a different force and the little example does not refute it. -/
theorem iii25III26SoughtImagesNeedNotBeEndorsed :
    iii25FavorableImage .oneself ∧ iii25FavorableImage .beloved ∧
    iii25UnfavorableImage .disliked ∧
    ¬ iii25AssertsOf .oneself ∧ ¬ iii25AssertsOf .beloved ∧ ¬ iii25AssertsOf .disliked :=
  ⟨.inl rfl,.inr rfl,rfl,id,id,id⟩

inductive III27Person where
  | relevantSimilarity | incidentalSimilarity
  deriving DecidableEq
def iii27SharesSomeFeature (_ : III27Person) : Prop := True
def iii27ObservedWithAffect (_ : III27Person) : Prop := True
def iii27NoPriorAttachment (_ : III27Person) : Prop := True
def iii27ReplicatesOwnAffection (p : III27Person) : Prop := p = .relevantSimilarity

theorem iii27SimilarityNeedNotSupplySameBodilyAffection :
    (∀ p, iii27SharesSomeFeature p ∧ iii27ObservedWithAffect p ∧ iii27NoPriorAttachment p) ∧
    iii27ReplicatesOwnAffection .relevantSimilarity ∧
    ¬ iii27ReplicatesOwnAffection .incidentalSimilarity :=
  ⟨fun _ => ⟨trivial,trivial,trivial⟩,rfl,III27Person.noConfusion⟩

end EthicaOriginalLocal
#print axioms EthicaOriginalLocal.iii22III24AttributedPolarityGivesOrientation
#print axioms EthicaOriginalLocal.iii23OppositeDirectionNeedNotPreserveForce
#print axioms EthicaOriginalLocal.iii25III26SoughtImagesNeedNotBeEndorsed
#print axioms EthicaOriginalLocal.iii27SimilarityNeedNotSupplySameBodilyAffection

namespace EthicaOriginalLocal
theorem iii25III26PresentationSenseIsEnough
    {O : Type} (seeksShowing seeksExcluding : O → Prop)
    (x : O) (pos : P) (neg : Q)
    (showing : P → seeksShowing x) (excluding : Q → seeksExcluding x) :
    seeksShowing x ∧ seeksExcluding x :=
  ⟨showing pos,excluding neg⟩
end EthicaOriginalLocal
#print axioms EthicaOriginalLocal.iii25III26PresentationSenseIsEnough
