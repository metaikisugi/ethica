import Ethica.Closed.ScopedCommonGood
import Ethica.Closed.CommonHighestGood
import Ethica.Closed.AffectiveComparisons

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency)
  (L : EthicaPartIV.Agreement F.V.evaluation F.V.effort)
  (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)

/-- Transfer of the desired good and comparison of the force of that
desire are independent: ranking compatible people does not establish benevolence. -/
structure RationalConcernLaws where
  wantsSelf : F.M.Thing → F.M.Thing → Prop
  wantsOther : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  goodIsEndOfEffort : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  shareableEnd : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  divineUnderstandingAt : F.M.Thing → F.M.Thing → Nat → Prop
  impactHere : F.M.Thing → F.M.Thing → F.M.Thing → Nat → Nat
  desireHere : F.M.Thing → F.M.Thing → F.M.Thing → Nat → Nat
  rationalUnderstandingLocatesTheShareableEnd :
    ∀ (D : DerivationBridges F.N) (P : RationalEffortLaws F D) h k x e i o,
      goodIsEndOfEffort h x e → U.understandsIn h i →
      P.asAnEffortOfUnderstanding h e i → L.agrees h k o → shareableEnd h k x
  desireOfSameEndExtendsToOther :
    ∀ h k x, wantsSelf h x → shareableEnd h k x → wantsOther h k x
  divineUnderstandingStrengthensImpactInThisDesire :
    ∀ h k x g, F.M.God g → wantsOther h k x → ∀ a b,
      divineUnderstandingAt h g a → divineUnderstandingAt h g b → a < b →
      impactHere h k x a < impactHere h k x b
  sameImpactStrengthensSameDesire :
    ∀ h k x, wantsOther h k x → ∀ a b, a < b → desireHere h k x a < desireHere h k x b

theorem IV37 (A : F.asAgency.ConstitutionalContext) (D : DerivationBridges F.N)
    (P : RationalEffortLaws F D) (J : RationalConcernLaws F L U)
    (g h k x e : F.M.Thing) (o : F.M.Operation) (hg : F.M.God g)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h)
    (reason : F.V.practical.reasonDirects h e) (agrees : L.agrees h k o)
    (aim : J.goodIsEndOfEffort h x e) (wants : J.wantsSelf h x) :
    J.wantsOther h k x ∧ ∀ a b, J.divineUnderstandingAt h g a → J.divineUnderstandingAt h g b →
      a < b → J.desireHere h k x (J.impactHere h k x a) < J.desireHere h k x (J.impactHere h k x b) := by
  obtain ⟨_,i,scope,understands⟩ := F.IV26RationalEffort A D P U h e hh fh reason
  have shared := J.rationalUnderstandingLocatesTheShareableEnd D P h k x e i o aim understands scope agrees
  have extend := J.desireOfSameEndExtendsToOther h k x wants shared
  refine ⟨extend,fun a b ha hb order => ?_⟩
  let States := { n : Nat // J.divineUnderstandingAt h g n }
  letI : LT States := ⟨fun x y => x.val < y.val⟩
  let drive : States → Nat := fun s => J.impactHere h k x s.val
  exact ThroughIIIEmbodied.III37 drive (J.desireHere h k x)
    (fun a b less => J.divineUnderstandingStrengthensImpactInThisDesire h k x g hg extend
      a.val b.val a.property b.property less)
    (J.sameImpactStrengthensSameDesire h k x extend) (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) order

end EthicaClosed.ThroughIVAgency


namespace EthicaClosed.ThroughIIConstitution

variable (F : ThroughIIConstitution)

/-- A specified plan keeps both the beneficiary and the exact idea.
Shareability does not infer the plan itself. -/
def SharedCognitivePlan
    (plan : F.M.Thing → F.M.Thing → F.M.Idea → Prop)
    (h k : F.M.Thing) (i : F.M.Idea) : Prop :=
  F.cognitiveGreatest h i ∧ F.cognitiveGreatest k i ∧ plan h k i

theorem IV37SharedCognitivePlanIff
    (plan : F.M.Thing → F.M.Thing → F.M.Idea → Prop)
    (h k g : F.M.Thing) (i u v : F.M.Idea)
    (god : F.M.God g)
    (witnessH : F.cognitiveCandidate h u) (witnessK : F.cognitiveCandidate k v)
    (targetH : F.M.TargetBearer (F.M.ideatum u) = g)
    (targetK : F.M.TargetBearer (F.M.ideatum v) = g) :
    F.SharedCognitivePlan plan h k i ↔
      F.cognitiveCandidate h i ∧ F.cognitiveCandidate k i ∧
      F.M.TargetBearer (F.M.ideatum i) = g ∧ plan h k i := by
  have a := F.IV36GreatestIffDivineBearer h g i u god witnessH targetH
  have b := F.IV36GreatestIffDivineBearer k g i v god witnessK targetK
  exact ⟨fun ⟨p,q,r⟩ => ⟨(a.mp p).1,(b.mp q).1,(a.mp p).2,r⟩,
    fun ⟨p,q,r,s⟩ => ⟨a.mpr ⟨p,r⟩,b.mpr ⟨q,r⟩,s⟩⟩

end EthicaClosed.ThroughIIConstitution
