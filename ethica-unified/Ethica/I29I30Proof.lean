import Ethica.I28Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- An actual thing cannot vary across cases with the same divine order
    on this interpretation. This is not timeless existence in every
    possible case independently of its causal conditions. -/
theorem I29 : S.val.val.I29Statement := by
  classical
  obtain ⟨g,hg,determines,_⟩ := I26 S
  refine ⟨g,hg,?_⟩
  intro x hx w v hw hv sameOrder
  have survival : S.val.val.existsIn w x ↔ S.val.val.existsIn v x := by
    by_cases eq : x = g
    · subst x
      have nec := I11GivenCandidate S g hg
      exact ⟨fun _ => nec v hv,fun _ => nec w hw⟩
    · have scope := S.property.b18ActualEffectInIntellectScope g x hg hx eq
      have prod := S.property.b29ActualNonGodIsProduced g x hg hx eq (I16c1 S g hg x scope)
      have h := I24c S g x hg eq hx prod
      exact S.property.b29ConservationFixesExistenceGivenSameOrder g x w v hg h.2.2.1 h.2.2.2 hw hv sameOrder
  refine ⟨survival,fun o => ⟨?_,I27 S g w x o hg hw⟩⟩
  constructor
  · intro determinesHere
    exact (Core.A3 S.val).1 v g (.operation x o)
      (S.property.b27DivineDeterminationIsOperative g v x o hg hv (determines w x o hw determinesHere))
  · intro determinesThere
    exact (Core.A3 S.val).1 w g (.operation x o)
      (S.property.b27DivineDeterminationIsOperative g w x o hg hw (determines v x o hv determinesThere))

theorem ModeCannotBeSubstance (x : S.val.val.Thing) (mode : S.val.val.Mode x) :
    ¬ S.val.val.Substance x := by
  intro self
  obtain ⟨y,ne,_,through⟩ := (Core.D5 S.val x).mp mode
  exact ((Core.D3 S.val x).mp self.2) ⟨y,ne,through⟩

/-- I.29 scholium distinguishes God as free cause and actual modes as
    effects depending on God. Attribute coordinates are a separate type. -/
theorem I29Schol : ∃ g, S.val.val.NaturaNaturans g ∧
    (∀ a, S.val.val.AttributeOf a g → S.val.val.NaturaNaturansAttribute g a) ∧
    ∀ x, S.val.val.Exists x → S.val.val.Mode x → S.val.val.NaturaNaturata g x := by
  obtain ⟨g,hg,free,_⟩ := I17c2 S
  obtain ⟨d,hd,_,things,_⟩ := I15 S
  obtain ⟨_,_,_,unique,_⟩ := I14 S
  have actual (e : S.val.val.Thing) (he : S.val.val.God e) : S.val.val.Exists e :=
    I11GivenCandidate S e he S.val.val.actualCase S.property.b13ActualCaseAdmissible
  have align := (unique d (actual d hd) hd.1).trans (unique g (actual g hg) hg.1).symm
  refine ⟨g,⟨hg,free⟩,fun a ha => ⟨⟨hg,free⟩,ha,hg.2.2.2 a ha⟩,?_⟩
  intro x hx mode
  have different : x ≠ g := fun eq => ModeCannotBeSubstance S x mode (eq.symm ▸ hg.1)
  have scope := S.property.b18ActualEffectInIntellectScope g x hg hx different
  exact ⟨mode,align ▸ (things x hx).1,align ▸ (things x hx).2,(I16 S g hg).1 x scope⟩

/-- “Nothing else” is a range restriction on the actual intellect,
    not the claim that every finite intellect contains every attribute. -/
theorem I30 : S.val.val.I30Statement := by
  classical
  obtain ⟨g,hg,modes⟩ := I25c S
  refine ⟨g,hg,?_⟩
  intro x i inte contained
  have truth := S.property.b30IntellectHasTrueIdeas x i inte contained
  have actual := S.property.b30AgreementMakesObjectActual i (Core.A6 S.val i truth)
  by_cases eq : S.val.val.TargetBearer (S.val.val.ideatum i) = g
  · obtain ⟨f,_,attr⟩ := hg.2.1
    exact ⟨f 0,attr 0,S.property.b30IdeaInIntellectOccupiesTheObjectAttribute g i (f 0) hg (attr 0) (.inl eq),.inl eq⟩
  · obtain ⟨aff,a,attr,oa,_⟩ := modes _ actual eq
    exact ⟨a,attr,S.property.b30IdeaInIntellectOccupiesTheObjectAttribute g i a hg attr (.inr oa),.inr ⟨aff,oa⟩⟩

theorem I31 : S.val.val.I31Statement := by
  obtain ⟨g,source,_,induced⟩ := I29Schol S
  refine ⟨g,source,?_⟩
  intro x hx act
  have mode := S.property.b31ActOfThoughtIsMode x hx act
  have nat := induced x hx mode
  exact ⟨nat,fun also => ModeCannotBeSubstance S x mode also.1.1,
    S.property.b31ActIsUnderThoughtAttribute g x source.1 hx act mode nat.2.2.1⟩

end EthicaPartI.Extended
