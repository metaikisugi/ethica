import Ethica.I24Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

theorem I24c : S.val.val.I24cStatement := by
  intro g x hg ne hx prod
  have noDuration : ¬ S.val.val.essenceInvolvesDuration x := fun h =>
    I24 S g x hg ne prod (S.property.b24cIntrinsicDurationEntailsIntrinsicExistence x h)
  obtain ⟨s,ground⟩ := S.property.b24cUltimateConservationExists x hx noDuration
  have sc := S.property.b24cUltimateSustainerIsIntrinsic s x ground
  have sub := S.property.b24SelfCausedThingIsSubstantial s sc
  obtain ⟨d,_,hd,unique⟩ := I14c1 S
  have hgReal := I11GivenCandidate S g hg S.val.val.actualCase S.property.b13ActualCaseAdmissible
  have same := (unique s (S.property.b08SubstantialEssenceIsActual s sub sc) sub).trans
    (unique g hgReal hg.1).symm
  exact ⟨S.property.b06ProductionIsExistenceCause g x prod,noDuration,
    same ▸ ground,same ▸ S.property.b24cUltimateSustainerCausesDuration s x ground⟩

theorem ModeWhenDifferentFromGod (g x : S.val.val.Thing)
    (hg : S.val.val.God g) (hx : S.val.val.Exists x) (ne : x ≠ g) :
    S.val.val.Mode x := by
  obtain ⟨d,_,hd,unique⟩ := I14c1 S
  have real := I11GivenCandidate S g hg S.val.val.actualCase S.property.b13ActualCaseAdmissible
  exact (I04Classification S x hx).resolve_left fun sub =>
    ne ((unique x hx sub).trans (unique g real hg.1).symm)

theorem I25 : S.val.val.I25Statement := by
  classical
  obtain ⟨g,hg,_,being,_⟩ := I15 S
  refine ⟨g,hg,?_⟩
  intro x hx ne
  have mode := ModeWhenDifferentFromGod S g x hg hx ne
  have target := S.property.b18ActualEffectInIntellectScope g x hg hx ne
  refine ⟨I16c1 S g hg x target,?_⟩
  apply Classical.byContradiction
  intro absent
  have noConcept := S.property.b25AbsenceOfEssenceCauseAllowsConceptionWithout g x hg mode absent
  exact ((being x hx).2).elim (fun self => ne self.1) noConcept

/-- A separate I.16 path, with its own essence-causation bridge. -/
theorem I25ScholFromI16 : S.val.val.I25Statement := by
  obtain ⟨g,hg,_⟩ := I11 S
  refine ⟨g,hg,?_⟩
  intro x hx ne
  have target := S.property.b18ActualEffectInIntellectScope g x hg hx ne
  exact ⟨I16c1 S g hg x target,
    S.property.b25ScholNaturalConsequenceIncludesEssenceCause g x hg target ((I16 S g hg).1 x target)⟩

theorem I25c : S.val.val.I25cStatement := by
  obtain ⟨g,hg,_⟩ := I15 S
  obtain ⟨d,_,hd,unique⟩ := I14c1 S
  refine ⟨g,hg,?_⟩
  intro x hx ne
  obtain ⟨s,ss,aff⟩ := ModeWhenDifferentFromGod S g x hg hx ne
  have real := I11GivenCandidate S g hg S.val.val.actualCase S.property.b13ActualCaseAdmissible
  have same := (unique s (S.property.b08SubstantialEssenceIsActual s ss (I07 S s ss)) ss).trans
    (unique g real hg.1).symm
  have inGod : S.val.val.isAffectionOf x g := same ▸ aff
  exact ⟨inGod,S.property.b25cModalAffectionHasDeterminateAttribute g x hg inGod⟩

end EthicaPartI.Extended

namespace EthicaPartI.Audit

/-- When the same distinct effect is conceived through the cause and
    follows from its nature, the two local transport conditions are
    equivalent to essence causation itself. Their universal scopes
    need not agree. -/
theorem i25TwoBridgesAgreeAtSharedPair (M : EthicaPartI) (g x : M.Thing)
    (through : M.through x g) (natural : M.followsFromNature g x) :
    ((¬ M.causes g (.essence x) → ¬ M.through x g) ↔ M.causes g (.essence x)) ∧
    ((M.followsFromNature g x → M.causes g (.essence x)) ↔ M.causes g (.essence x)) := by
  exact ⟨⟨fun b => Classical.byContradiction (fun absent => b absent through),
      fun has absent _ => absent has⟩,⟨fun b => b natural,fun has _ => has⟩⟩

end EthicaPartI.Audit
