import Ethica.PartII.BridgeAxioms
import Ethica.I34ToI36

namespace EthicaPartII.Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

/-- Align the I.25c cause and the designated bearer via actual substance
    uniqueness, without taking I.25c as a proof argument. -/
private theorem commonModeAttribute (g x : S.val.val.Thing)
    (hg : S.val.val.God g) (hx : S.val.val.Exists x) (mode : S.val.val.Mode x) :
    ∃ a, S.val.val.AttributeOf a g ∧ S.val.val.ofAttribute x a := by
  obtain ⟨d,hd,source⟩ := EthicaPartI.Extended.I25c S
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 S
  have actual (y : S.val.val.Thing) (hy : S.val.val.God y) : S.val.val.Exists y :=
    EthicaPartI.Extended.I11GivenCandidate S y hy S.val.val.actualCase S.property.b13ActualCaseAdmissible
  have same := (unique d (actual d hd) hd.1).trans (unique g (actual g hg) hg.1).symm
  have ne : x ≠ d := fun e => EthicaPartI.Extended.ModeCannotBeSubstance S x mode (e.symm ▸ hd.1)
  obtain ⟨_,a,ha,assigned,_⟩ := source x hx ne
  exact ⟨a,same ▸ ha,assigned⟩

theorem II01 (g : S.val.val.Thing) (hg : S.val.val.God g) :
    ∃ a, S.val.val.AttributeOf a g ∧ S.val.val.thoughtAttribute a ∧
      ∀ y, T.val.val.particularThought y → S.val.val.ofAttribute y a := by
  obtain ⟨h,_,_,_,hh,actual,_,_,_⟩ := T.val.property.a4
  obtain ⟨x,hx,mode,thought⟩ :=
    T.property.b01ThinkingHasAModalWitness h actual hh (T.val.property.a2 h hh)
  obtain ⟨a,ga,xa⟩ := commonModeAttribute S g x hg hx mode
  exact ⟨a,ga,T.property.b01DifferentThoughtsShareAttribute a x thought xa⟩

theorem II02 (g : S.val.val.Thing) (hg : S.val.val.God g) :
    ∃ a, S.val.val.AttributeOf a g ∧ T.val.val.extendsAttribute a ∧
      ∀ y, T.val.val.particularExtension y → S.val.val.ofAttribute y a := by
  obtain ⟨h,x,a,_,_,_,_,sensed,_⟩ := T.val.property.a4
  obtain ⟨hx,mode,extension⟩ := T.property.b02SensedBodyHasAModalWitness h x a sensed
  obtain ⟨b,gb,xb⟩ := commonModeAttribute S g x hg hx mode
  exact ⟨b,gb,T.property.b02DifferentExtendedModesShareAttribute b x extension xb⟩

/-- One *same* idea underlies the capability, actual existence and
    dependence conclusions. In particular I.35 applies to its formal
    mode and not to the objects represented by the idea. -/
theorem II03 (g : S.val.val.Thing) (hg : S.val.val.God g) :
    ∃ i, T.val.val.comprehensiveIdeaOf i g ∧
      S.val.val.ExistsNecessarily (T.val.val.ideaMode i) ∧
      S.val.val.InGod g (T.val.val.ideaMode i) := by
  obtain ⟨a,ga,it,_⟩ := II01 S T g hg
  obtain ⟨i,full,power,_⟩ := T.property.b03ThoughtAndNatureConsequencesYieldComprehensiveCandidate
    g a hg ga it (EthicaPartI.Extended.I16 S g hg).1
  have nec := EthicaPartI.Extended.I35 S g (T.val.val.ideaMode i) hg power
  obtain ⟨d,hd,ad,dep,_⟩ := EthicaPartI.Extended.I15 S
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 S
  have ac := S.property.b13ActualCaseAdmissible
  have ag := EthicaPartI.Extended.I11GivenCandidate S g hg S.val.val.actualCase ac
  have dg := (unique d (ad S.val.val.actualCase ac) hd.1).trans (unique g ag hg.1).symm
  exact ⟨i,full,nec,dg ▸ (dep _ (nec S.val.val.actualCase ac)).1⟩

end EthicaPartII.Extended
#print axioms EthicaPartII.Extended.II03
