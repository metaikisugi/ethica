import Ethica.I04Proof
import Ethica.EarlyCountermodels

namespace EthicaPartI.Audit

def sameProfiles : EthicaPartI := { blank with isAttributeOf _ _ := True }

def sameProfilesCore : CoreModel := ⟨sameProfiles,
  ⟨allCoreInBlank.d1,allCoreInBlank.d2Cross,allCoreInBlank.d3,allCoreInBlank.d5,allCoreInBlank.a1,allCoreInBlank.a2,allCoreInBlank.a3,allCoreInBlank.a4,allCoreInBlank.a5,allCoreInBlank.a6,allCoreInBlank.a7⟩⟩

theorem i04NotCoreValid : ∃ S : CoreModel.{0},
    (∀ x, S.val.Exists x → S.val.SubstanceOrMode x) ∧ ¬ S.val.I04Statement := by
  refine ⟨sameProfilesCore,fun _ _ => .inl ⟨trivial,trivial⟩,?_⟩
  intro h
  rcases h false true trivial trivial Bool.noConfusion with ⟨a,ha | ha⟩ | ⟨r,m,s,hm | hm⟩
  · exact ha.2 ⟨true,⟨⟨trivial,trivial⟩,.inl rfl⟩,trivial⟩
  · exact ha.2 ⟨false,⟨⟨trivial,trivial⟩,.inl rfl⟩,trivial⟩
  · exact hm.1.2.1
  · exact hm.1.2.1

/-- The substance false has one attribute; true has that same attribute
    and one more. Difference of profiles does not imply disjointness. -/
def overlappingProfiles : EthicaPartI := { blank with
  isAttributeOf a x := a = false ∨ x = true
}

def overlappingCore : CoreModel := ⟨overlappingProfiles,
  ⟨allCoreInBlank.d1,allCoreInBlank.d2Cross,allCoreInBlank.d3,allCoreInBlank.d5,allCoreInBlank.a1,allCoreInBlank.a2,allCoreInBlank.a3,allCoreInBlank.a4,allCoreInBlank.a5,allCoreInBlank.a6,allCoreInBlank.a7⟩⟩

theorem rightHasSecondAttribute : overlappingCore.val.AttributeProfile true true :=
  ⟨true,⟨⟨trivial,trivial⟩,.inl rfl⟩,.inr rfl⟩

theorem leftLacksSecondAttribute : ¬ overlappingCore.val.AttributeProfile false true := by
  rintro ⟨s,⟨_,eq | impossible⟩,ha⟩
  · rcases ha with bad | good
    · exact Bool.noConfusion bad
    · exact Bool.noConfusion (eq.trans good)
  · exact impossible

theorem i04InOverlappingCore : overlappingCore.val.I04Statement := by
  intro x y _ _ ne
  cases x <;> cases y
  · exact False.elim (ne rfl)
  · exact .inl ⟨true,.inr ⟨rightHasSecondAttribute,leftLacksSecondAttribute⟩⟩
  · exact .inl ⟨true,.inl ⟨rightHasSecondAttribute,leftLacksSecondAttribute⟩⟩
  · exact False.elim (ne rfl)

theorem i05AttributeBranchGap :
    ∃ S : CoreModel.{0},
      S.val.I04Statement ∧ S.val.I01Statement ∧ S.val.I02Statement ∧
      ¬ S.val.I05Statement := by
  refine ⟨overlappingCore,i04InOverlappingCore,fun _ _ _ h => h.elim,?_,?_⟩
  · intro _ _ _ _ disj
    exact False.elim (disj ⟨false,.inl rfl,.inl rfl⟩)
  · intro h
    exact Bool.noConfusion (h false true false trivial trivial ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
      (.inl rfl) (.inl rfl))

#print axioms i04NotCoreValid
#print axioms i05AttributeBranchGap

end EthicaPartI.Audit
