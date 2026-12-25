import Ethica.Pure.ExistenceExplanation
import Ethica.I04Proof
import Ethica.EarlyProofs
namespace EthicaPartI.Extended
variable (S : ExtendedModel)

private theorem agreesOnSubstance (x : S.val.val.Thing)
    (hx : S.val.val.Exists x) (sx : S.val.val.Substance x) :
    ∃ i, S.val.val.agreesWith i (.existence x) := by
  obtain ⟨i,truth,ide⟩ := S.property.b05TrueSubstanceIdea x hx sx
  exact ⟨i,ide ▸ Core.A6 S.val i truth⟩

/-- The two printed discrimination branches are separate. The change
    from considering a substance with its affections to considering it
    in itself requires a named additional principle. -/
theorem I05 : S.val.val.I05Statement := by
  classical
  intro x y a hx hy sx sy ax ay
  apply Classical.byContradiction
  intro ne
  rcases I04 S x y hx hy ne with ⟨b,h | h⟩ | aff
  · exact h.2 ((S.property.b05SharedAttributeMatchesProfiles x y a hx hy sx sy ax ay b).mp h.1)
  · exact h.2 ((S.property.b05SharedAttributeMatchesProfiles x y a hx hy sx sy ax ay b).mpr h.1)
  · obtain ⟨m,am,reverse⟩ | ⟨m,am,reverse⟩ :=
      S.property.b05AffectionContrastRequiresReversePriority x y sx sy aff
        (agreesOnSubstance S x hx sx) (agreesOnSubstance S y hy sy)
        ((Core.D3 S.val x).mp sx.2) ((Core.D3 S.val y).mp sy.2)
    · exact (I01 S x m sx am).2 reverse
    · exact (I01 S y m sy am).2 reverse

/-- I.6, independently of the corollary. Actuality enters only after
    assuming production, and both participants then lie in I.5’s scope. -/
theorem I06 : S.val.val.I06Statement := by
  intro x y sx sy ne prod
  have realized := S.property.b06ProductionMakesEndpointsActual y x prod
  have noShared : S.val.val.DisjointAttributes y x := by
    rintro ⟨a,ay,ax⟩
    exact ne (I05 S y x a realized.1 realized.2 sy sx ay ax)
  exact I03 S y x ne (I02 S y x sy sx noShared)
    (S.property.b06ProductionIsExistenceCause y x prod)

/-- Preserves classification and the I.6 branch. The source's separately
    labelled aliter supplies the otherwise missing argument for the mode. -/
theorem I06cMainRepaired : S.val.val.I06cStatement := by
  intro x y sx ne prod
  have hy := (S.property.b06ProductionMakesEndpointsActual y x prod).1
  rcases I04Classification S y hy with sy | _mode
  · exact I06 S x y sx sy ne prod
  · exact I06cAliter S x y sx ne prod

/-- I.7 through the repaired main corollary. Named repairs are
    inherited; cause coverage is local to I.7. -/
theorem I07 : S.val.val.I07Statement := by
  intro x sx
  obtain ⟨c,hc⟩ := S.property.b07ExistenceCauseCoverage x sx
  classical
  by_cases same : c = x
  · exact (S.property.bD1CauseCoordinate x sx).mp (same ▸ hc)
  · exact False.elim
      (I06cMainRepaired S x c sx same
        (S.property.b07ForeignExistenceCauseIsProduction c x sx same hc))

/-- A3 supplies coverage at a specified case of obtaining. The
    existence-as-obtaining reading is an explicit input; the
    unconditional b07ExistenceCauseCoverage field is not used. -/
theorem I07FromObtaining (x : S.val.val.Thing) (sx : S.val.val.Substance x)
    (w : S.val.val.Case) (obtained : S.val.val.obtains w (.existence x)) :
    S.val.val.SelfCause x := by
  rcases EthicaPure.existenceExplanationCases S.val w x obtained with own | ⟨c,ne,given⟩
  · exact (S.property.bD1CauseCoordinate x sx).mp own.1
  · exact False.elim (I06cMainRepaired S x c sx ne
      (S.property.b07ForeignExistenceCauseIsProduction c x sx ne given.1))

end EthicaPartI.Extended

namespace EthicaPartI.Audit

/-- On the shared-attribute scope I.5 itself entails that the two
    attribute profiles coincide; this bridge is not justified by A6. -/
theorem i05ImpliesSharedProfile (M : EthicaPartI) (i5 : M.I05Statement)
    (x y : M.Thing) (a : M.Attribute) (hx : M.Exists x) (hy : M.Exists y)
    (sx : M.Substance x) (sy : M.Substance y)
    (ax : M.AttributeOf a x) (ay : M.AttributeOf a y) (b : M.Attribute) :
    M.AttributeProfile x b ↔ M.AttributeProfile y b :=
  (i5 x y a hx hy sx sy ax ay) ▸ Iff.rfl

end EthicaPartI.Audit
