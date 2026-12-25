import Ethica.BridgeAxioms
namespace EthicaPartI
namespace Extended
variable (S : ExtendedModel)

/-- CNR 127–131. Definition 5 supplies a bearer; the bridge says it
    can be taken as the very substance whose affection is in question. -/
theorem I01 : S.val.val.I01Statement := by
  intro s x hs hx
  have mode : S.val.val.Mode x := ⟨s,hs,hx⟩
  have bearer := (Core.D5 S.val x).mp mode
  obtain ⟨ne,_,ht⟩ := S.property.b01KeepsSameBearer s x hs hx bearer
  exact ⟨ht,fun reverse => ((Core.D3 S.val s).mp hs.2) ⟨x,ne.symm,reverse⟩⟩

theorem I02 : S.val.val.I02Statement := by
  intro x y sx sy disjoint shared
  have independent := (Core.D3 S.val x).mp sx.2
  exact independent (S.property.b02CommonNeedsOutsideConcept x y sx sy disjoint shared)

theorem I03 : S.val.val.I03Statement := by
  intro x y ne none cause
  have includes := (Core.A4 S.val x (.existence y) cause).2
  exact (Core.A5 S.val x y none).2
    (S.property.b03InclusionOnExistenceTarget x y ne includes)

/-- I.6c alternative, not the printed primary route 194–198.
    A4’s dependence half is the wording actually used by the source. -/
theorem I06cAliter : S.val.val.I06cStatement := by
  intro x y sx different produced
  have cause := S.property.b06ProductionIsExistenceCause y x produced
  have dependence := (Core.A4 S.val y (.existence x) cause).1
  exact ((Core.D3 S.val x).mp sx.2)
    ⟨y,different,S.property.b06cKnowledgeDependenceOnExistenceTarget y x different dependence⟩

/-- I.7's source conclusion consumes the original's I.6c statement,
    proved here by its explicitly labelled alternative. -/
theorem I07ViaAliter : S.val.val.I07Statement := by
  intro x sx
  obtain ⟨c,hc⟩ := S.property.b07ExistenceCauseCoverage x sx
  classical
  by_cases same : c = x
  · exact (S.property.bD1CauseCoordinate x sx).mp (same ▸ hc)
  · exact False.elim
      (I06cAliter S x c sx same (S.property.b07ForeignExistenceCauseIsProduction c x sx same hc))

end Extended

namespace Audit
/-- Isolate the other links so that cause coverage is not assumed
    on the reverse/diagnostic direction. -/
theorem i07EquivalentToCoverageUnderScope (M : EthicaPartI)
    (exclusion : M.I06cStatement)
    (transfer : ∀ c x, M.Substance x → c ≠ x →
      M.causes c (.existence x) → M.produces c x)
    (coordinate : ∀ x, M.Substance x →
      (M.causes x (.existence x) ↔ M.SelfCause x)) :
    M.I07Statement ↔ (∀ x, M.Substance x → ∃ c, M.causes c (.existence x)) := by
  constructor
  · intro i7 x sx
    exact ⟨x,(coordinate x sx).mpr (i7 x sx)⟩
  · intro cover x sx
    obtain ⟨c,hc⟩ := cover x sx
    classical
    by_cases same : c = x
    · exact (coordinate x sx).mp (same ▸ hc)
    · exact False.elim (exclusion x c sx same (transfer c x sx same hc))

end Audit
end EthicaPartI
