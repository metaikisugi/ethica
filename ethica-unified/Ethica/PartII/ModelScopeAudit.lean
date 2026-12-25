import Ethica.PartII.II11II12

namespace EthicaPartII
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

theorem actualExistenceImpliesCompleteOrderNecessity
    (x : S.val.val.Thing) (actual : S.val.val.Exists x) :
    S.val.val.ExistsNecessarily x := by
  intro w hw
  classical
  apply Classical.byContradiction
  intro absent
  exact globalAbsenceConflictsWithI33 S x actual ⟨w,hw,absent⟩

/-- The former bridge took ordinary complete-order necessity.
    This would rule out *every* actual primary ideatum for any human,
    not just the stable infinite effects of I.21/22 used in II.11. -/
theorem overbroadII11BridgeRulesOutActualPrimaryObject
    (old : ∀ h i x, T.val.val.primaryIdeaFor i h → S.val.val.ideatum i = .existence x →
      S.val.val.ExistsNecessarily x → ∀ w, T.val.val.intrinsicCaseAdmissible w →
        T.val.val.intrinsicExists w h)
    (h x : S.val.val.Thing) (i : S.val.val.Idea)
    (human : T.val.val.human h) (primary : T.val.val.primaryIdeaFor i h)
    (denotes : S.val.val.ideatum i = .existence x) (actual : S.val.val.Exists x) : False := by
  obtain ⟨_,w,_,hw,_,absent⟩ := (T.val.property.a1 h human).2
  exact absent (old h i x primary denotes (actualExistenceImpliesCompleteOrderNecessity S x actual) w hw)

end EthicaPartII
#print axioms EthicaPartII.overbroadII11BridgeRulesOutActualPrimaryObject
