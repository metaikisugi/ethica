import Ethica.I29I30Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

theorem I32 : S.val.val.I32Statement := by
  intro w x o hw hx will act
  have needed : ∃ c, c ≠ x ∧ S.val.val.causes c (.existence x) ∧ S.val.val.determinesThis c x o := by
    rcases S.property.b32VolitionsFiniteOrStable x hx will with finite | stable
    · let node : S.val.val.FiniteOperativeState w := ⟨(x,o),finite,act⟩
      obtain ⟨chain,first,step⟩ := I28 S w hw node
      have edge := step 0
      rw [first] at edge
      exact ⟨(chain 1).val.1,edge⟩
    · have mode := S.property.b31ActOfThoughtIsMode x hx (.inr (.inl will))
      obtain ⟨g,hg,routes⟩ := I23 S
      obtain ⟨a,ha,assigned,route⟩ := routes x mode stable
      have thought := S.property.b32VolitionRouteUsesThought a x will assigned route
      have distinct : g ≠ x := fun same => ModeCannotBeSubstance S x mode (same ▸ hg.1)
      exact ⟨g,distinct,S.property.b32InfiniteVolitionHasDeterminerThroughThought g a x o hg ha thought will route⟩
  refine ⟨needed,?_⟩
  intro free
  obtain ⟨c,ne,cause,determines⟩ := needed
  exact (S.property.b32ExternalCauseExcludesIntrinsicSufficiency c x o ne cause determines) free.1.1

theorem I32c1 : S.val.val.I32c1Statement :=
  fun _ w x o _ hw hx will act _ => (I32 S w x o hw hx will act).2

/-- Common causal-order invariance, not identity of will and motion. -/
theorem I32c2 : S.val.val.I32c2Statement := by
  obtain ⟨_,_,order⟩ := I29 S
  intro x w v hx _ hw hv same
  have fixed := order x hx w v hw hv same
  exact ⟨fixed.1,fun o => (fixed.2 o).1⟩

/-- Modal irreducibility of the order is a further premise beyond I.29:
    an alternative order would require a numerically different God. -/
theorem I33 : S.val.val.I33Statement := by
  classical
  obtain ⟨g,hg,order⟩ := I29 S
  obtain ⟨d,_,hd,unique⟩ := I14c1 S
  have actual (x : S.val.val.Thing) (god : S.val.val.God x) : S.val.val.Exists x :=
    I11GivenCandidate S x god S.val.val.actualCase S.property.b13ActualCaseAdmissible
  refine ⟨g,hg,?_⟩
  intro w v hw hv
  have same : S.val.val.sameDivineOrder w v := by
    apply Classical.byContradiction
    intro other
    obtain ⟨e,he,ne⟩ := S.property.b33VariantOrderRequiresDifferentGod g w v hg hw hv (I16 S g hg).1 other
    exact ne ((unique e (actual e he) he.1).trans (unique g (actual g hg) hg.1).symm)
  exact ⟨same,fun x hx =>
    ⟨(order x hx w v hw hv same).1,fun o => ((order x hx w v hw hv same).2 o).1⟩⟩

end EthicaPartI.Extended
