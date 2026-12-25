import Ethica.PartII.SharedPerceptionModel
import Ethica.PartII.II14

namespace EthicaPartII.Audit

open EthicaPartI.Audit

private theorem positiveBody (x : Nat) (hx : x ≠ (0 : Nat)) :
    episodeII.Body x :=
  ⟨⟨(0 : Nat),⟨rfl,rfl⟩,hx,rfl⟩,
    (0 : Nat),(1 : Nat),mixedGodAt (O := Bool),rfl,rfl,⟨hx,rfl⟩,⟨hx,rfl⟩⟩

def episodeMotion : BodyMotion episodeII where
  motionAt w t x := if (show Bool from w) then .rest else .moving ((show Nat from x) + if (show Bool from t) then (2 : Nat) else (1 : Nat))
  admissibleTime _ := True
  simpleBody _ := True
  isMotionRestOperation _ := True
  operationAgreesWithState w _ o := w = o
  jointlyDeterminesEffect x y o :=
    x = (4 : Nat) ∧ (if (show Bool from o) then y = (9 : Nat) else y = (8 : Nat))
  participatesInEffectNature _ _ := True
  impactAgainstImmovableBody x y o := ((x = (8 : Nat) ∧ y = (9 : Nat)) ∨ (x = (5 : Nat) ∧ y = (6 : Nat))) ∧ o = true
  equalityOfIncidentAndReflectedAngle o := o = true
  reflectionContinuesMotion o := o = true

theorem episodeInitialPhysics : InitialPhysicsLaws episodeMotion := by
  constructor
  · intro x _
    exact ⟨false,false,true,(show Nat from x)+(1 : Nat),(show Nat from x)+(2 : Nat),trivial,trivial,trivial,by omega,rfl,rfl⟩
  · intro x y _ _ eq
    have h : Motion.moving ((show Nat from x)+(1 : Nat)) = Motion.moving ((show Nat from y)+(1 : Nat)) := eq false false trivial trivial
    exact Nat.succ.inj (Motion.moving.inj h)
  · intro x _
    exact ⟨⟨false,false,(show Nat from x)+(1 : Nat),trivial,trivial,rfl⟩,⟨true,false,trivial,trivial,rfl⟩⟩

theorem episodeInteraction : InteractionLaws episodeMotion :=
  ⟨fun _ _ _ _ => ⟨trivial,trivial⟩,fun _ _ _ h => ⟨h.2,h.2⟩⟩

private def externalSource (o : Bool) : Nat := if o then (9 : Nat) else (8 : Nat)

def episodeBodyParts : HumanBodyVocabulary episodeMotion where
  minDiversity := (2 : Nat)
  bodyPartOf p b := b = (4 : Nat) ∧ (p = (5 : Nat) ∨ p = (6 : Nat) ∨ p = (7 : Nat))
  intricatelyComposite p := (5 : Nat) ≤ (show Nat from p) ∧ (show Nat from p) ≤ (7 : Nat)
  partKind p := p
  fluidPart p := p = (5 : Nat)
  softPart p := p = (6 : Nat)
  hardPart p := p = (7 : Nat)
  externallyAffects e z o := e = externalSource o ∧ (4 : Nat) ≤ (show Nat from z) ∧ (show Nat from z) ≤ (7 : Nat)
  disposesExternal b e o := b = (4 : Nat) ∧ e = externalSource o
  movesExternal b e o := b = (4 : Nat) ∧ e = externalSource o
  continuouslyDependsForRenewal b e := b = (4 : Nat) ∧ (e = (8 : Nat) ∨ e = (9 : Nat))
  repeatedlyDrivesPartInto e p q := e = (8 : Nat) ∧ p = (5 : Nat) ∧ q = (6 : Nat)
  surfaceChangesOnRepeatedImpact e p q := e = (8 : Nat) ∧ p = (5 : Nat) ∧ q = (6 : Nat)
  impressesTraceOf q p e := e = (8 : Nat) ∧ p = (5 : Nat) ∧ q = (6 : Nat)

private def twoOperations (i : Fin (2 : Nat)) : Bool := decide (i.val = (1 : Nat))
private theorem twoOperationsInj (i j : Fin (2 : Nat)) (h : twoOperations i = twoOperations j) : i = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  unfold twoOperations at h
  by_cases a : i.val = (1 : Nat) <;> by_cases b : j.val = (1 : Nat) <;> simp_all <;> omega

private theorem externalIsBody (o : Bool) : episodeII.Body (externalSource o) :=
  positiveBody _ (by cases o <;> decide)

private theorem externalNotBodyFour (o : Bool) : externalSource o ≠ 4 := by
  cases o <;> decide

private theorem externalToBody (o : Bool) :
    ∃ e, episodeII.Body e ∧ e ≠ (4 : Nat) ∧ episodeBodyParts.disposesExternal (4 : Nat) e o :=
  ⟨externalSource o,externalIsBody o,externalNotBodyFour o,rfl,rfl⟩

theorem episodeSixBodyPostulates : SixBodyPostulates episodeBodyParts := by
  constructor
  · decide
  · intro h b _ hd _
    have hb : b = (4 : Nat) := hd.2
    subst b
    refine ⟨⟨fun i => i.val+(5 : Nat),?_,fun i j e => Fin.ext (Nat.add_right_cancel e)⟩,
      ⟨(5 : Nat),(6 : Nat),⟨rfl,.inl rfl⟩,⟨rfl,.inr (.inl rfl)⟩,(by decide : (5 : Nat) ≠ (6 : Nat))⟩⟩
    intro i
    have hi : i.val < 2 := i.isLt
    have alt : i.val = (0 : Nat) ∨ i.val = 1 := by omega
    refine ⟨⟨rfl,?_⟩,⟨?_,?_⟩⟩
    rotate_left
    · change 5 ≤ i.val + 5; omega
    · change i.val + 5 ≤ 7; omega
    exact alt.elim (fun e => .inl (congrArg (·+(5 : Nat)) e)) (fun e => .inr (.inl (congrArg (·+(5 : Nat)) e)))
  · intro h b _ hd _
    have hb : b = (4 : Nat) := hd.2
    subst b
    exact ⟨⟨(5 : Nat),⟨rfl,.inl rfl⟩,rfl⟩,⟨(6 : Nat),⟨rfl,.inr (.inl rfl)⟩,rfl⟩,
      ⟨(7 : Nat),⟨rfl,.inr (.inr rfl)⟩,rfl⟩⟩
  · intro h b _ hd _ z hz
    have hb : b = (4 : Nat) := hd.2
    subst b
    have range : (4 : Nat) ≤ (show Nat from z) ∧ (show Nat from z) ≤ 7 := by
      rcases hz with eq | ⟨_,eq | eq | eq⟩ <;>
        have e : (show Nat from z) = _ := eq <;> omega
    exact ⟨twoOperations,fun i => ⟨_,externalIsBody (twoOperations i),
      externalNotBodyFour (twoOperations i),rfl,range⟩,twoOperationsInj⟩
  · intro h b _ hd _
    have hb : b = (4 : Nat) := hd.2
    subst b
    refine ⟨fun i => i.val + (8 : Nat),?_,fun i j e => Fin.ext (Nat.add_right_cancel e)⟩
    intro i
    have hi : i.val < 2 := i.isLt
    have alt : i.val = (0 : Nat) ∨ i.val = 1 := by omega
    exact ⟨positiveBody (i.val + 8) (by omega), (show i.val + 8 ≠ 4 by omega),rfl,
      alt.elim (fun e => .inl (congrArg (·+(8 : Nat)) e)) (fun e => .inr (congrArg (·+(8 : Nat)) e))⟩
  · intro h b p q e _ _ _ _ _ _ _ _ _ repeated
    exact ⟨repeated,repeated⟩
  · intro h b _ hd _
    have hb : b = (4 : Nat) := hd.2
    subst b
    exact ⟨⟨twoOperations,fun i => externalToBody (twoOperations i),twoOperationsInj⟩,
      ⟨twoOperations,fun i => externalToBody (twoOperations i),twoOperationsInj⟩⟩


theorem episodeII14PerceptionBridges : PerceptionBridges episodeBodyParts :=
  ⟨fun _ _ _ _ hd _ => hd.2,fun _ _ _ _ hd _ => hd.2⟩

theorem wholeBodyInputAndOutputPerceived :
    ∃ b, episodeII.Body b ∧ episodeII.directMindObject (3 : Nat) b ∧
      AtLeast perceptionBase.Operation (2 : Nat)
        (fun o => AffectedInput episodeBodyParts b o ∧ PerceivesBodilyOperation (N := episodeII) (3 : Nat) b o) ∧
      AtLeast perceptionBase.Operation (2 : Nat)
        (fun o => AffectingOutput episodeBodyParts b o ∧ PerceivesBodilyOperation (N := episodeII) (3 : Nat) b o) := by
  obtain ⟨b,hb,hd,_,hi,ho⟩ :=
    Extended.II14 perceptionBaseExtended episodeIIExtended episodeIIHumanEssence
      episodeIIMindConstitution oneMindPartBridges episodeIIFiniteIdeas oneOccurrenceBridges
      oneMindBodyBridges episodeMotion episodeBodyParts episodeSixBodyPostulates
      episodeII14PerceptionBridges (3 : Nat) (0 : Nat) rfl trivial (mixedGodAt (O := Bool))
  exact ⟨b,hb,hd,hi,ho⟩

theorem unscopedInputBridgeFails :
    ¬ (∀ b o, AffectedInput episodeBodyParts b o → episodeII.objectOccurrence b o) := by
  intro all
  exact (by decide : (5 : Nat) ≠ (4 : Nat))
    (all (5 : Nat) false ⟨(8 : Nat),positiveBody (8 : Nat) (by decide),(by decide : (8 : Nat) ≠ (5 : Nat)),rfl,
      (by decide : (4 : Nat) ≤ (5 : Nat)),(by decide : (5 : Nat) ≤ (7 : Nat))⟩)

theorem concretePost5Trace :
    episodeBodyParts.surfaceChangesOnRepeatedImpact (8 : Nat) (5 : Nat) (6 : Nat) ∧
      episodeBodyParts.impressesTraceOf (6 : Nat) (5 : Nat) (8 : Nat) :=
  episodeSixBodyPostulates.post5RepeatedImpactChangesSurfaceAndImpressesTrace
    (3 : Nat) (4 : Nat) (5 : Nat) (6 : Nat) (8 : Nat)
    rfl ⟨rfl,rfl⟩ (positiveBody 4 (by decide))
    ⟨rfl,.inl rfl⟩ ⟨rfl,.inr (.inl rfl)⟩ rfl rfl
    (positiveBody 8 (by decide)) (by decide : (8 : Nat) ≠ 4) ⟨rfl,rfl,rfl⟩

theorem unrestrictedBodyFinitenessFails :
    ¬ BodyMotionBridges episodeMotion := by
  intro laws
  have f := laws.bL3BodyHasFiniteDeterminateExistence (1 : Nat) (positiveBody (1 : Nat) (by decide)) trivial
  exact (by decide : ¬ (3 : Nat) ≤ (1 : Nat)) f.2.1


/-- Choose the operation to agree with this case. The body itself is
    not changed by replacing the operation witness. -/
theorem episodeFiniteBodyPredecessor : FiniteBodyPredecessorBridge episodeMotion := by
  constructor
  intro w g x a o p _ _ _ _ _ _ _
  have f : perceptionBase.FiniteDeterminate p.val.1 := p.property.1
  have ge : 3 ≤ (show Nat from p.val.1) := f.2.1
  exact ⟨⟨⟨(p.val.1,w),f,trivial⟩,positiveBody (show Nat from p.val.1) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) ge)),trivial,rfl⟩,rfl⟩

/-- A nonvacuous common-model specialization of the finite reading
    of L3. Informally, the body numbered 4 has predecessors 5, 6, … . -/
theorem episodeBodyChainFromFour :
    ∃ s : Nat → BodyState episodeMotion false,
      ∀ n, (show Nat from (s n).val.val.1) = n + 4 := by
  have finiteFour : perceptionBase.FiniteDeterminate (4 : Nat) :=
    ⟨trivial, (by decide : 3 ≤ (4 : Nat)), (), (5 : Nat),
      (by decide : (5 : Nat) ≠ 4),⟨(by decide : 3 ≤ (4 : Nat)),(by decide : 3 ≤ (5 : Nat))⟩,
      (by decide : 3 ≤ (4 : Nat)),rfl⟩
  let z : BodyState episodeMotion false :=
    ⟨⟨((4 : Nat),false),finiteFour,trivial⟩,positiveBody 4 (by decide),trivial,rfl⟩
  obtain ⟨s,base,step⟩ :=
    Extended.bodyLemma3 perceptionBaseExtended episodeIIExtended episodeMotion
      episodeFiniteBodyPredecessor false trivial z
  refine ⟨s,?_⟩
  intro n
  induction n with
  | zero =>
    exact congrArg (fun q : BodyState episodeMotion false => (show Nat from q.val.val.1)) base
  | succ n ih =>
    have lower : 3 ≤ (show Nat from (s (n+1)).val.val.1) := (s (n+1)).val.property.1.2.1
    rcases (step n).2.2 with zero | next
    · exact False.elim ((by decide : ¬ 3 ≤ (0 : Nat)) (zero ▸ lower))
    · have e : (show Nat from (s (n+1)).val.val.1) = (show Nat from (s n).val.val.1) + 1 := next.2
      exact e.trans (by omega)


theorem notEveryPredecessorOperationAgrees :
    ∃ p : perceptionBase.FiniteOperativeState false,
      perceptionBase.causes p.val.1 (.existence (4 : Nat)) ∧
      perceptionBase.determinesThis p.val.1 (4 : Nat) false ∧
      ¬ episodeMotion.operationAgreesWithState false p.val.1 p.val.2 := by
  have f : perceptionBase.FiniteDeterminate (5 : Nat) :=
    ⟨trivial,(by decide : 3 ≤ (5 : Nat)),(),(6 : Nat),(by decide : (6 : Nat) ≠ 5),
      ⟨(by decide : 3 ≤ (5 : Nat)),(by decide : 3 ≤ (6 : Nat))⟩,
      (by decide : 3 ≤ (5 : Nat)),rfl⟩
  exact ⟨⟨((5 : Nat),true),f,trivial⟩,
    .inr ⟨(by decide : 3 ≤ (4 : Nat)),.inl rfl⟩,
    .inr ⟨(by decide : 3 ≤ (4 : Nat)),rfl⟩,Bool.noConfusion⟩

end EthicaPartII.Audit

#print axioms EthicaPartII.Audit.episodeSixBodyPostulates
#print axioms EthicaPartII.Audit.wholeBodyInputAndOutputPerceived
#print axioms EthicaPartII.Audit.unrestrictedBodyFinitenessFails

#print axioms EthicaPartII.Audit.concretePost5Trace
#print axioms EthicaPartII.Audit.episodeBodyChainFromFour
#print axioms EthicaPartII.Audit.notEveryPredecessorOperationAgrees
