import Ethica.I32I33Proof

namespace EthicaPartI
variable (M : EthicaPartI)

/-- Absolute proximity in CNR 1000–1007 refers here to production
    from the unmodified attribute and actual dependence, not a metric
    ranking of two causes within one kind. -/
def AbsolutelyProximate (g x : M.Thing) : Prop :=
  (∃ a, M.AttributeOf a g ∧ M.followsDirectFromAttribute a x) ∧
  M.produces g x ∧ M.InGod g x ∧ M.ConceivedThroughGod g x ∧ M.ultimateConserves g x

namespace Extended
variable (S : ExtendedModel)

theorem I28sAbsoluteProximityAndMediation :
    ∃ g, S.val.val.God g ∧
      (∀ a x, S.val.val.AttributeOf a g → S.val.val.Mode x →
        S.val.val.followsDirectFromAttribute a x → S.val.val.AbsolutelyProximate g x) ∧
      (∀ x, S.val.val.Mode x → S.val.val.StableInfiniteEffect x →
        (∃ a, S.val.val.AttributeOf a g ∧ S.val.val.AbsoluteRootRoute a x) ∧
        S.val.val.InGod g x ∧ S.val.val.ConceivedThroughGod g x) := by
  obtain ⟨g,hg,_,being,_⟩ := I15 S
  obtain ⟨d,hd,routes⟩ := I23 S
  obtain ⟨_,_,_,unique⟩ := I14c1 S
  have actual (y : S.val.val.Thing) (hy : S.val.val.God y) : S.val.val.Exists y :=
    I11GivenCandidate S y hy S.val.val.actualCase S.property.b13ActualCaseAdmissible
  have dg : d = g := (unique d (actual d hd) hd.1).trans (unique g (actual g hg) hg.1).symm
  refine ⟨g,hg,?_,?_⟩
  · intro a x ha mode raw
    have h := (I21 S g a x hg ha raw).2.2 S.val.val.actualCase S.property.b13ActualCaseAdmissible
    have ne : x ≠ g := fun e => ModeCannotBeSubstance S x mode (e.symm ▸ hg.1)
    have cause := I16c1 S g hg x (S.property.b18ActualEffectInIntellectScope g x hg h ne)
    have prod := S.property.b29ActualNonGodIsProduced g x hg h ne cause
    exact ⟨⟨a,ha,raw⟩,prod,(being x h).1,(being x h).2,(I24c S g x hg ne h prod).2.2.1⟩
  · intro x mode stable
    have h := stable.2.2 S.val.val.actualCase S.property.b13ActualCaseAdmissible
    obtain ⟨a,ha,_,route⟩ := routes x mode stable
    exact ⟨⟨a,dg ▸ ha,route⟩,(being x h).1,(being x h).2⟩

end Extended
end EthicaPartI

#print axioms EthicaPartI.Extended.I28sAbsoluteProximityAndMediation
