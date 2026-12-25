import Ethica.I08ToI10

namespace EthicaPartI

theorem censusHasSize (M : EthicaPartI) (k : M.Kind) (x : M.Thing) :
    ∃ size, M.CensusSize k x size := by
  classical
  by_cases h : ∃ n, M.ExactCensus k x n
  · obtain ⟨n,hn⟩ := h
    exact ⟨some n,hn⟩
  · exact ⟨none,h⟩

namespace Extended
variable (S : ExtendedModel)

/-- CNR 284–297: separately locate the count's reason, then
    transfer it to the individuals. No citation of I.5. -/
theorem I08s2PluralExternalCause (k : S.val.val.Kind) (x : S.val.val.Thing)
    (plural : S.val.val.PluralCensus k x) :
    ∃ c size, S.val.val.ActualCensusReason c k x size ∧
      ¬ S.val.val.reasonInKindNature c k x ∧
      ∀ y, S.val.val.CensusMember k x y → c ≠ y ∧ S.val.val.causes c (.existence y) := by
  obtain ⟨size,hsize⟩ := censusHasSize S.val.val k x
  obtain ⟨c,hc⟩ := S.property.b08s2PluralCensusHasReason k x size plural hsize
    (fun y hy => S.property.b08s2ActualIndividualHasCause y hy.1)
  have outside : ¬ S.val.val.reasonInKindNature c k x :=
    fun hin => S.property.b08s2DefinitionDoesNotFixMultiplicity k x size
      (S.property.b08s2InternalReasonWouldFixDefinition c k x size hc hin)
  exact ⟨c,size,hc,outside,
    S.property.b08s2ExternalCensusReasonTransmitsToIndividuals c k x size hc outside⟩

/-- CNR 298–305: unique actual individual of a substantial nature.
    I.7 via I.6c Aliter is the checked route for substantial actuality, not the
    independent argument about true ideas in CNR 254–269. -/
theorem I08s2SameNatureUnique (k : S.val.val.Kind) (x : S.val.val.Thing)
    (sx : S.val.val.Substance x) :
    S.val.val.CensusMember k x x ∧ ∀ y, S.val.val.CensusMember k x y → x = y := by
  have hx := S.property.b08SubstantialEssenceIsActual x sx (I07ViaAliter S x sx)
  have own : S.val.val.CensusMember k x x := ⟨hx,.inl rfl⟩
  refine ⟨own,?_⟩
  intro y hy
  classical
  apply Classical.byContradiction
  intro neq
  obtain ⟨c,_,_,_,each⟩ := I08s2PluralExternalCause S k x ⟨x,y,own,hy,neq⟩
  obtain ⟨ne,cause⟩ := each x own
  exact I06cAliter S x c sx ne
    (S.property.b07ForeignExistenceCauseIsProduction c x sx ne cause)

/-- Exact-twenty example. The finite count is an illustrative assumption,
    not an empirical claim or a premise of I.8. -/
theorem I08s2TwentyExample (k : S.val.val.Kind) (x : S.val.val.Thing)
    (twenty : S.val.val.ExactCensus k x 20) :
    ∃ c, S.val.val.ActualCensusReason c k x (some 20) ∧
      ¬ S.val.val.reasonInKindNature c k x ∧
      ∀ y, S.val.val.CensusMember k x y → c ≠ y ∧ S.val.val.causes c (.existence y) := by
  obtain ⟨f,inj,surj⟩ := twenty
  have plural : S.val.val.PluralCensus k x := by
    refine ⟨(f 0).val,(f 1).val,(f 0).property,(f 1).property,?_⟩
    intro e
    exact (by decide : (0 : Fin 20) ≠ 1) (inj 0 1 (Subtype.ext e))
  obtain ⟨c,hc⟩ := S.property.b08s2PluralCensusHasReason k x (some 20) plural
    ⟨f,inj,surj⟩ (fun y hy => S.property.b08s2ActualIndividualHasCause y hy.1)
  have outside := fun h => S.property.b08s2DefinitionDoesNotFixMultiplicity k x (some 20)
    (S.property.b08s2InternalReasonWouldFixDefinition c k x (some 20) hc h)
  exact ⟨c,hc,outside,
    S.property.b08s2ExternalCensusReasonTransmitsToIndividuals c k x (some 20) hc outside⟩

end Extended
end EthicaPartI

#print axioms EthicaPartI.Extended.I08s2SameNatureUnique
#print axioms EthicaPartI.Extended.I08s2TwentyExample
