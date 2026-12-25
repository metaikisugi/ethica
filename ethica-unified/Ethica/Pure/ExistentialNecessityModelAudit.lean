import Ethica.Pure.ExistentialNecessity
import Ethica.I11Model

namespace EthicaPure.Audit
open EthicaPartI EthicaPartI.Audit

private def caseAvailability (w : Bool) : EthicaTarget Bool Unit → Prop
  | .existence x => w = false ∨ x = true
  | _ => True

def absenceWithOperativeAgreement : EthicaPartI := { twoWitnessNat false with
  existsIn w x := (w = (false : Bool)) ∨ (x = (true : Bool))
  operative w c t := c = (false : Bool) ∧ caseAvailability w t
  obtains w t := caseAvailability w t }

def absenceWithOperativeAgreementCore : CoreModel :=
  ⟨absenceWithOperativeAgreement,by
    have h := twoWitnessNatCore false
    refine ⟨h.d1,h.d2Cross,h.d3,h.d5,?_,h.a2,?_,h.a4,h.a5,h.a6,h.a7⟩
    · intro x _
      cases x
      · exact .inl rfl
      · exact .inr ⟨false,Bool.noConfusion,rfl,rfl⟩
    · exact ⟨fun _ _ _ evidence => evidence.2.2,
        fun _ _ no haveIt => no ⟨(false : Bool),rfl,rfl,haveIt⟩⟩⟩

theorem i11CountermodelWithModalCausalAgreementAfterI07 :
    let S := absenceWithOperativeAgreementCore
    let M := S.val
    M.I07Statement ∧ M.God (false : Bool) ∧ M.Exists (false : Bool) ∧
    ¬ M.conceivableNonexistence (false : Bool) ∧
    (∀ w x, M.existsIn w x ↔ ∃ c, M.Given w c (.existence x)) ∧
    M.existsIn (true : Bool) (true : Bool) ∧ ¬ M.existsIn (true : Bool) (false : Bool) ∧
    ¬ M.I11Statement := by
  intro S M
  have candidate : M.God (false : Bool) := twoWitnessNatGod false
  refine ⟨fun _ sx => sx.1,candidate,.inl rfl,
    i11InconceivableAbsenceFromEssentialExistence S (false : Bool) candidate.1.1,
    ?_,.inr rfl,?_ ,?_⟩
  · intro w x
    exact obtainingIffSomeDeterminateCause S w (.existence x)
  · exact fun r => r.elim Bool.noConfusion Bool.noConfusion
  · rintro ⟨g,divine,all⟩
    have isFalse : g = (false : Bool) := divine.1.1
    subst g
    exact (all (true : Bool) trivial).elim Bool.noConfusion Bool.noConfusion

end EthicaPure.Audit
#print axioms EthicaPure.Audit.i11CountermodelWithModalCausalAgreementAfterI07
