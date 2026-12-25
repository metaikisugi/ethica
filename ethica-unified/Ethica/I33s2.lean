import Ethica.I31I33Scholia
import Ethica.I32I33Audit

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- CNR 1195–1214. Change of order across admissible cases is not
    change as elapsed time. The two moves (order → faculties, faculties
    → essence) receive distinct named bridges. -/
theorem I33s2DifferentDecreeChangesEssence
    (g : S.val.val.Thing) (w v : S.val.val.Case)
    (hg : S.val.val.God g) (hw : S.val.val.isCase w) (hv : S.val.val.isCase v)
    (diff : ¬ S.val.val.sameDivineOrder w v) :
    (¬ S.val.val.sameDivineIntellectAcrossCases g w v ∨
      ¬ S.val.val.sameDivineVolitionAcrossCases g w v) ∧
      ¬ S.val.val.sameDivineEssenceAcrossCases g w v := by
  classical
  have deny : ¬ (S.val.val.sameDivineIntellectAcrossCases g w v ∧
      S.val.val.sameDivineVolitionAcrossCases g w v) := fun h =>
    diff (S.property.b33sSameFacultiesFixDecree g w v hg hw hv h.1 h.2)
  refine ⟨?_,fun e => deny (S.property.b33sActualFacultiesNotSeparateFromEssence g w v hg hw hv e)⟩
  by_cases hi : S.val.val.sameDivineIntellectAcrossCases g w v
  · exact .inr (fun hv' => deny ⟨hi,hv'⟩)
  · exact .inl hi

end EthicaPartI.Extended

namespace EthicaPartI.Audit

theorem i33s2OrderCanVaryWithoutAnyFacultyChangeInCore :
    ∃ S : CoreModel.{0}, ∃ g w v, S.val.God g ∧ S.val.isCase w ∧ S.val.isCase v ∧
      ¬ S.val.sameDivineOrder w v ∧ S.val.sameDivineEssenceAcrossCases g w v ∧
      S.val.sameDivineIntellectAcrossCases g w v ∧ S.val.sameDivineVolitionAcrossCases g w v :=
  ⟨distinctOrdersCore,(0 : Nat),false,true,infiniteGod,trivial,trivial,
    Bool.noConfusion,trivial,trivial,trivial⟩

def varyingIntellectSameEssence : EthicaPartI := { distinctOrdersSameGod with
  sameDivineIntellectAcrossCases _ w v := w = v
}

def varyingIntellectCore : CoreModel := ⟨varyingIntellectSameEssence,by
  have h := distinctOrdersCore.property
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i33s2DecreeFacultyLinkAloneDoesNotFixEssence :
    ∃ S : CoreModel.{0},
      (∀ g w v, S.val.God g → S.val.isCase w → S.val.isCase v →
        S.val.sameDivineIntellectAcrossCases g w v → S.val.sameDivineVolitionAcrossCases g w v →
        S.val.sameDivineOrder w v) ∧
      ∃ g w v, S.val.God g ∧ S.val.isCase w ∧ S.val.isCase v ∧
        ¬ S.val.sameDivineOrder w v ∧ S.val.sameDivineEssenceAcrossCases g w v :=
  ⟨varyingIntellectCore,(fun _ _ _ _ _ _ same _ => same),
    (0 : Nat),false,true,infiniteGod,trivial,trivial,Bool.noConfusion,trivial⟩

end EthicaPartI.Audit

#print axioms EthicaPartI.Extended.I33s2DifferentDecreeChangesEssence
#print axioms EthicaPartI.Audit.i33s2DecreeFacultyLinkAloneDoesNotFixEssence
