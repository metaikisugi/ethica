import Ethica.PartIII.Conduct

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W}
variable {J : ImaginationVocabulary Q} {E : AffectiveRecall J}
variable {D : AssociatedPower E} {V : PreservationImages D}

inductive Stance | loves | hates | wants

def Stance.Holds (D : AssociatedPower E) (s : Stance) (h x : M.Thing) (t : M.Time) : Prop :=
  match s with
  | .loves => D.Loves h x t
  | .hates => D.Hates h x t
  | .wants => E.Desire h x t

structure ReciprocityBridges {R : AffectionContent W} (B : ConductBridges V) (K : ImitationBridges D R) where
  imaginesStance : M.Thing → M.Thing → M.Thing → Stance → M.Time → Prop
  earlierSupport : M.Thing → M.Thing → Stance → M.Case → Prop
  imitatedSupport : M.Thing → M.Thing → M.Thing → Stance → M.Case → Prop
  wavering : M.Thing → M.Thing → M.Time → Prop
  enjoysObjectAlone : M.Thing → M.Thing → M.Thing → M.Time → Prop
  cannotEnjoyJointly : M.Thing → M.Thing → M.Thing → Prop
  preventsExclusiveHoldingAim : M.Thing → M.Thing → M.Thing → M.Time → Prop
  similarPersons : M.Thing → M.Thing → Prop
  prioritizesImage : M.Thing → M.Thing → M.Time → Prop
  seeksOtherPersonsJoy : M.Thing → M.Thing → M.Time → Prop
  seeksCreditInTheirView : M.Thing → M.Thing → M.Time → Prop
  alternativeToNeutrality : M.Thing → M.Thing → M.Time → Prop
  b31ScopeAndSameObject :
    ∀ h other x s t, K.noPriorAffectToward h other t → imaginesStance h other x s t → s.Holds D h x t
  b31DifferentDirectionsConflict :
    ∀ h x t, D.Loves h x t → D.Hates h x t → wavering h x t
  b32ImitatedJoyMakesObjectDesirable :
    ∀ h other x t, K.noPriorAffectToward h other t → similarPersons h other →
      enjoysObjectAlone h other x t → E.Desire h x t
  b32ExclusiveAccessImaginedAsObstacle :
    ∀ h other x t, E.Desire h x t → enjoysObjectAlone h other x t →
      cannotEnjoyJointly h other x → ∃ y, D.Harm h y t ∧ E.attributesExternally h x y t
  b32RemovingTheObstacleConcernsHoldingNotPerson :
    ∀ h other x y t, enjoysObjectAlone h other x t → cannotEnjoyJointly h other x →
      D.Harm h y t → E.attributesExternally h x y t → preventsExclusiveHoldingAim h other x t
  b33LovePrioritizesBeloved : ∀ h e t, D.Loves h e t → prioritizesImage h e t
  b33ScopedTransferToBelovedsJoy :
    ∀ h e t, similarPersons h e → prioritizesImage h e t →
      (K.noPriorAffectToward h e t ∨ alternativeToNeutrality h e t) → seeksOtherPersonsJoy h e t

namespace ReciprocityBridges
variable {B : ConductBridges V} {R : AffectionContent W} {K : ImitationBridges D R}
variable (C : ReciprocityBridges B K)

def StrictlyMoreStable (h other x : M.Thing) (s : Stance) : Prop :=
  ∃ c, M.isCase c ∧ ¬ C.earlierSupport h x s c ∧ C.imitatedSupport h other x s c

theorem III31 (h other x : M.Thing) (t : M.Time) (s : Stance)
    (neutral : K.noPriorAffectToward h other t) (original : C.earlierSupport h x s M.actualCase)
    (observed : C.imaginesStance h other x s t)
    (distinctSupport : C.StrictlyMoreStable h other x s) :
    s.Holds D h x t ∧
      (∀ c, M.isCase c → C.earlierSupport h x s c →
        C.earlierSupport h x s c ∨ C.imitatedSupport h other x s c) ∧
      ∃ c, M.isCase c ∧ ¬ C.earlierSupport h x s c ∧
        (C.earlierSupport h x s c ∨ C.imitatedSupport h other x s c) ∧
        (C.earlierSupport h x s M.actualCase) := by
  have copied := C.b31ScopeAndSameObject h other x s t neutral observed
  obtain ⟨c,allowed,absent,new⟩ := distinctSupport
  exact ⟨copied,fun _ _ old => Or.inl old,⟨c,allowed,absent,Or.inr new,original⟩⟩

theorem III31Conflict (h other x : M.Thing) (t : M.Time)
    (neutral : K.noPriorAffectToward h other t) :
    (D.Loves h x t → C.imaginesStance h other x .hates t → C.wavering h x t) ∧
    (D.Hates h x t → C.imaginesStance h other x .loves t → C.wavering h x t) :=
  ⟨fun love aversion => C.b31DifferentDirectionsConflict h x t love
      (C.b31ScopeAndSameObject h other x .hates t neutral aversion),
   fun hate reverse => C.b31DifferentDirectionsConflict h x t
      (C.b31ScopeAndSameObject h other x .loves t neutral reverse) hate⟩

theorem III32 (h other x : M.Thing) (t : M.Time) (neutral : K.noPriorAffectToward h other t)
    (similar : C.similarPersons h other) (image : C.enjoysObjectAlone h other x t)
    (exclusive : C.cannotEnjoyJointly h other x) : C.preventsExclusiveHoldingAim h other x t := by
  have wants := C.b32ImitatedJoyMakesObjectDesirable h other x t neutral similar image
  obtain ⟨y,harm,cause⟩ := C.b32ExclusiveAccessImaginedAsObstacle h other x t wants image exclusive
  exact C.b32RemovingTheObstacleConcernsHoldingNotPerson h other x y t image exclusive harm cause

def AimsAtReciprocity (h other : M.Thing) (t : M.Time) : Prop :=
  C.seeksOtherPersonsJoy h other t ∧ C.seeksCreditInTheirView h other t

theorem III33 (h other : M.Thing) (t : M.Time)
    (love : D.Loves h other t) (similar : C.similarPersons h other)
    (inScope : K.noPriorAffectToward h other t ∨ C.alternativeToNeutrality h other t)
    (creditAim : C.seeksCreditInTheirView h other t) : C.AimsAtReciprocity h other t :=
  ⟨C.b33ScopedTransferToBelovedsJoy h other t similar (C.b33LovePrioritizesBeloved h other t love) inScope,creditAim⟩

end ReciprocityBridges

theorem nestedButDistinctSupportDoesNotExpandCoverage :
    ∃ old fresh : Bool → Prop,
      (∃ c, old c ∧ fresh c) ∧ (∃ c, old c ∧ ¬ fresh c) ∧
      (∀ c, old c ∨ fresh c ↔ old c) :=
  ⟨fun _ => True,fun c => c = true,⟨true,trivial,rfl⟩,
    ⟨false,trivial,Bool.noConfusion⟩,fun _ => ⟨fun _ => trivial,Or.inl⟩⟩

theorem seekingJoyNeedNotSeekCredit :
    ∃ joy credit : Bool → Prop, joy false ∧ ¬ credit false :=
  ⟨fun _ => True,fun _ => False,trivial,id⟩

end EthicaPartIII
#print axioms EthicaPartIII.ReciprocityBridges.III31
#print axioms EthicaPartIII.ReciprocityBridges.III31Conflict
#print axioms EthicaPartIII.ReciprocityBridges.III32
#print axioms EthicaPartIII.ReciprocityBridges.III33
