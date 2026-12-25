import Ethica.PartII.II13
import Ethica.PartII.BodyOrganization

namespace EthicaPartII

variable {M : EthicaPartI}

/-- A state notation for the first, simple-body section of the physical
    interlude. General body identity is not reduced to this profile. -/
inductive Motion where
  | rest
  | moving (speed : Nat)
deriving DecidableEq

structure BodyMotion (N : Vocabulary M) where
  motionAt : M.Case → M.Time → M.Thing → Motion
  admissibleTime : M.Time → Prop
  simpleBody : M.Thing → Prop
  isMotionRestOperation : M.Operation → Prop
  operationAgreesWithState : M.Case → M.Thing → M.Operation → Prop
  jointlyDeterminesEffect : M.Thing → M.Thing → M.Operation → Prop
  participatesInEffectNature : M.Thing → M.Operation → Prop
  impactAgainstImmovableBody : M.Thing → M.Thing → M.Operation → Prop
  equalityOfIncidentAndReflectedAngle : M.Operation → Prop
  reflectionContinuesMotion : M.Operation → Prop

variable {N : Vocabulary M} (V : BodyMotion N)

/-- A1 totality is enforced by the tagged state type; it is not an
    independent claim that a given body must take both states. -/
theorem motionOrRest (w : M.Case) (t : M.Time) (x : M.Thing) :
    V.motionAt w t x = .rest ∨ ∃ n, V.motionAt w t x = .moving n := by
  cases hs : V.motionAt w t x with
  | rest => exact .inl rfl
  | moving n => exact .inr ⟨n,rfl⟩

def HasSpeedVariation (x : M.Thing) : Prop :=
  ∃ w t u lo hi, M.isCase w ∧ V.admissibleTime t ∧ V.admissibleTime u ∧
    lo < hi ∧ V.motionAt w t x = .moving lo ∧ V.motionAt w u x = .moving hi

def CanMoveAndCanRest (x : M.Thing) : Prop :=
  (∃ w t n, M.isCase w ∧ V.admissibleTime t ∧ V.motionAt w t x = .moving n) ∧
  (∃ w t, M.isCase w ∧ V.admissibleTime t ∧ V.motionAt w t x = .rest)

structure InitialPhysicsLaws : Prop where
  ax2SpeedVariation : ∀ x, N.Body x → HasSpeedVariation V x
  noIndividuationBeyondMotionForSimplest :
    ∀ x y, V.simpleBody x → V.simpleBody y →
      (∀ w t, M.isCase w → V.admissibleTime t →
        V.motionAt w t x = V.motionAt w t y) → x = y
  possibleMoveAndRest : ∀ x, N.Body x → CanMoveAndCanRest V x

/-- Two new axioms after L3c. Joint affected/affecting participation
    is kept distinct from each object on its own sufficing as a cause. -/
structure InteractionLaws : Prop where
  ax1BothNaturesParticipate :
    ∀ x y o, V.jointlyDeterminesEffect x y o →
      V.participatesInEffectNature x o ∧ V.participatesInEffectNature y o
  ax2Reflection :
    ∀ x y o, V.impactAgainstImmovableBody x y o →
      V.reflectionContinuesMotion o ∧ V.equalityOfIncidentAndReflectedAngle o

structure BodyMotionBridges : Prop where
  bL2BodyIsParticularExtension : ∀ x, N.Body x → N.particularExtension x
  bL3BodyHasFiniteDeterminateExistence : ∀ x, N.Body x → M.Exists x → M.FiniteDeterminate x
  bL3FiniteCauseRetainsAttributeAndMotion :
    ∀ (w : M.Case) (g x : M.Thing) (a : M.Attribute) (o : M.Operation)
      (p : M.FiniteOperativeState w), N.Body x → N.extendsAttribute a →
      N.formalCauseAsAttribute g a (.existence x) →
      M.causes p.val.1 (.existence x) → M.determinesThis p.val.1 x o →
      V.isMotionRestOperation o → V.operationAgreesWithState w x o →
      N.Body p.val.1 ∧ V.isMotionRestOperation p.val.2 ∧
        V.operationAgreesWithState w p.val.1 p.val.2

def BodyState (w : M.Case) :=
  { z : M.FiniteOperativeState w //
    N.Body z.val.1 ∧ V.isMotionRestOperation z.val.2 ∧
      V.operationAgreesWithState w z.val.1 z.val.2 }

/-- The L3 proof, for a body already in the finite and operative
    domain of I.28, needs an operation of its predecessor which
    matches the motion/rest state. It does not need all extension
    modes to be finite, or every operation of the predecessor to match. -/
structure FiniteBodyPredecessorBridge : Prop where
  bL3PredecessorHasMatchingOperation :
    ∀ (w : M.Case) (g x : M.Thing) (a : M.Attribute) (o : M.Operation)
      (p : M.FiniteOperativeState w), N.Body x → N.extendsAttribute a →
      N.formalCauseAsAttribute g a (.existence x) →
      M.causes p.val.1 (.existence x) → M.determinesThis p.val.1 x o →
      V.isMotionRestOperation o → V.operationAgreesWithState w x o →
      ∃ q : BodyState V w, q.val.val.1 = p.val.1

theorem BodyMotionBridges.finitePredecessor (B : BodyMotionBridges V) :
    FiniteBodyPredecessorBridge V :=
  ⟨fun w g x a o p hb he hf hc hd hm hs =>
    ⟨⟨p,B.bL3FiniteCauseRetainsAttributeAndMotion w g x a o p hb he hf hc hd hm hs⟩,rfl⟩⟩

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)
variable (W : BodyMotion T.val.val)

/-- The substantial bearer is unique, but the bodies need not be.
    Motion-only individuation was taken as evident in the printed
    proof and is restricted here to simplest bodies. -/
theorem bodyLemma1 (A : InitialPhysicsLaws W) (x y : S.val.val.Thing)
    (hx : T.val.val.Body x) (hy : T.val.val.Body y) :
    (∃ g, S.val.val.Substance g ∧ S.val.val.isAffectionOf x g ∧ S.val.val.isAffectionOf y g) ∧
      (W.simpleBody x → W.simpleBody y →
        (∀ w t, S.val.val.isCase w → W.admissibleTime t →
          W.motionAt w t x = W.motionAt w t y) → x = y) := by
  obtain ⟨g,hg,xg⟩ := hx.1
  obtain ⟨d,hd,yd⟩ := hy.1
  obtain ⟨_,_,_,uniq⟩ := EthicaPartI.Extended.I14c1 S
  have exist (v) (sv : S.val.val.Substance v) : S.val.val.Exists v :=
    S.property.b08SubstantialEssenceIsActual v sv (EthicaPartI.Extended.I07 S v sv)
  have same := (uniq d (exist d hd) hd).trans (uniq g (exist g hg) hg).symm
  exact ⟨⟨g,hg,xg,same ▸ yd⟩,A.noIndividuationBeyondMotionForSimplest x y⟩

theorem bodyLemma2 (A : InitialPhysicsLaws W) (B : BodyMotionBridges W)
    (g : S.val.val.Thing) (hg : S.val.val.God g) :
    ∃ a, S.val.val.AttributeOf a g ∧ T.val.val.extendsAttribute a ∧
      ∀ x, T.val.val.Body x → S.val.val.ofAttribute x a ∧
        T.val.val.conceptInvolvesAttribute x a ∧ HasSpeedVariation W x ∧ CanMoveAndCanRest W x := by
  obtain ⟨a,ha,ext,each⟩ := II02 S T g hg
  refine ⟨a,ha,ext,?_⟩
  intro x hx
  have own := each x (B.bL2BodyIsParticularExtension x hx)
  exact ⟨own,T.property.b06AssignedAttributeCorrespondsToConcept x a own,
    A.ax2SpeedVariation x hx,A.possibleMoveAndRest x hx⟩

theorem bodyLemma3Step (B : FiniteBodyPredecessorBridge W)
    (w : S.val.val.Case) (hw : S.val.val.isCase w) (z : BodyState W w) :
    ∃ p : BodyState W w, p.val.val.1 ≠ z.val.val.1 ∧
      S.val.val.causes p.val.val.1 (.existence z.val.val.1) ∧
      S.val.val.determinesThis p.val.val.1 z.val.val.1 z.val.val.2 := by
  obtain ⟨g,a,hg,ha,ext,xa,_⟩ := z.property.1.2
  obtain ⟨p,ne,cause,determined⟩ := EthicaPartI.Extended.I28FinitePredecessor S w hw z.val
  have asAttr := (II06 S T g z.val.val.1 a hg z.val.property.1.1 z.property.1.1 ha xa).1
  obtain ⟨q,eq⟩ := B.bL3PredecessorHasMatchingOperation w g _ a _ p z.property.1 ext
    asAttr cause determined z.property.2.1 z.property.2.2
  exact ⟨q,eq.symm ▸ ne,eq.symm ▸ cause,eq.symm ▸ determined⟩

/-- Indefinitely many causal steps. Pairwise distinctness of every
    node (as opposed to adjacent nodes) is not concluded. -/
theorem bodyLemma3 (B : FiniteBodyPredecessorBridge W)
    (w : S.val.val.Case) (hw : S.val.val.isCase w) (z : BodyState W w) :
    ∃ s : Nat → BodyState W w, s 0 = z ∧ ∀ n,
      (s (n+1)).val.val.1 ≠ (s n).val.val.1 ∧
      S.val.val.causes (s (n+1)).val.val.1 (.existence (s n).val.val.1) ∧
      S.val.val.determinesThis (s (n+1)).val.val.1 (s n).val.val.1 (s n).val.val.2 := by
  classical
  let next (p : BodyState W w) := Classical.choose (bodyLemma3Step S T W B w hw p)
  let seq : Nat → BodyState W w := Nat.rec z (fun _ p => next p)
  exact ⟨seq,rfl,fun n => Classical.choose_spec (bodyLemma3Step S T W B w hw (seq n))⟩

end Extended
end EthicaPartII
#print axioms EthicaPartII.Extended.bodyLemma1
#print axioms EthicaPartII.Extended.bodyLemma2
#print axioms EthicaPartII.Extended.bodyLemma3
