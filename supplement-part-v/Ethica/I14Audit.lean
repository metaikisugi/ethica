import Ethica.I13I14Proof
import Ethica.EarlyCountermodels

namespace EthicaPartI.Audit

/-- g owns all affirmative attributes; another substance owns just
    attribute 0, which is outside that affirmative range. -/
def unexpressedSubstance : EthicaPartI := { blank with
  Attribute := Nat
  thoughtAttribute _ := False
  ideaUnderAttribute _ _ := True
  expressesAttributeDeterminately _ _ := False
  attributeDefinitionHolds _ _ _ := True
  attributeExistsInReading _ _ _ := False
  constitutiveGround _ _ := false
  attributeExpressedInCase _ _ _ := True
  attributeHoldsAtTime _ _ _ _ := True
  attributeHeldInView _ _ _ := True
  modificationHeldInView _ _ _ := True
  viewConstitutesEffect _ _ _ := True
  viewRelativeToLimiter _ _ _ := False
  isAttributeOf a x := match x with | false => a ≠ 0 | true => a = 0
  attributeNeeds _ _ := False
  expressesInfEternalEssence _ _ := True
  expressesEssenceWithoutNegation a := a ≠ 0
  representsAttribute _ _ := False
  ofAttribute _ _ := False
  followsDirectFromAttribute _ _ := False
  followsUnderModification _ _ _ := False
  divisionConceivedThrough _ _ := False
  essenceInvolvesExistence _ := True
  conceivableNonexistence _ := False
}

def unexpressedCore : CoreModel := ⟨unexpressedSubstance,by
  have h := allCoreInBlank
  exact ⟨fun _ => ⟨fun _ h => h,fun _ => trivial⟩,h.d2Cross,h.d3,h.d5,
    h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,fun _ h => h.elim⟩⟩

theorem unexpressedGod : unexpressedCore.val.God false := by
  refine ⟨⟨trivial,trivial⟩,⟨Nat.succ,fun _ _ e => Nat.succ.inj e,?_⟩,?_,fun _ _ => trivial⟩
  · intro n
    exact Nat.noConfusion
  · intro a h
    exact h

theorem i14AffirmativeAttributeGap :
    ∃ S : CoreModel.{0}, S.val.I05Statement ∧ S.val.I07Statement ∧
      S.val.I11Statement ∧ ¬ S.val.I14Statement := by
  refine ⟨unexpressedCore,?_,fun _ _ => trivial,⟨false,unexpressedGod,fun _ _ => trivial⟩,?_⟩
  · intro x y a _ _ _ _ ax ay
    cases x <;> cases y
    · rfl
    · exact False.elim (ax ay)
    · exact False.elim (ay ax)
    · rfl
  · rintro ⟨g,_,_,unique,_⟩
    exact Bool.noConfusion
      ((unique false trivial ⟨trivial,trivial⟩).trans
        (unique true trivial ⟨trivial,trivial⟩).symm)

#print axioms i14AffirmativeAttributeGap
end EthicaPartI.Audit
