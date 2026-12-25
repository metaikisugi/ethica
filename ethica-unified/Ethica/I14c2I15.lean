import Ethica.I13I14Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- Attribute tokens and things have different types. Each A1 branch
    requires an independently declared relation to the corresponding
    attribute. The unique substance comes from the preceding corollary. -/
theorem I14c2 : S.val.val.I14c2Statement := by
  obtain ⟨g,_,hg,unique⟩ := I14c1 S
  refine ⟨g,hg,?_⟩
  intro x hx bodyOrThought
  rcases I04Classification S x hx with sx | ⟨s,ss,hxs⟩
  · obtain ⟨a,ax,h⟩ := S.property.b14c2SubstantialBodyOrThoughtRepresentsAnAttribute x hx sx bodyOrThought
    exact ⟨a,(unique x hx sx) ▸ ax,.inl h⟩
  · obtain ⟨a,sa,ma⟩ := S.property.b14c2ModalBodyOrThoughtIsUnderABearerAttribute x s hx ss hxs bodyOrThought
    have occurs := S.property.b08SubstantialEssenceIsActual s ss (I07 S s ss)
    have equal := unique s occurs ss
    exact ⟨a,equal ▸ sa,.inr ⟨equal ▸ hxs,ma⟩⟩

/-- A mode is in, and conceived through, the particular substance
    bearing it. D5's existential formulation alone provides only some
    object; b01 identifies that object with the substantial bearer. -/
theorem I15ModeBearer (x s : S.val.val.Thing)
    (ss : S.val.val.Substance s) (mx : S.val.val.isAffectionOf x s) :
    S.val.val.inThing x s ∧ S.val.val.through x s := by
  have link := (Core.D5 S.val x).mp ⟨s,ss,mx⟩
  exact (S.property.b01KeepsSameBearer s x ss mx link).2

theorem I15 : S.val.val.I15Statement := by
  obtain ⟨g,hg,_,unique,_⟩ := I14 S
  have belongs (x : S.val.val.Thing) (either : S.val.val.SubstanceOrMode x) :
      S.val.val.InGod g x ∧ S.val.val.ConceivedThroughGod g x := by
    rcases either with sx | ⟨s,ss,mx⟩
    · have xActual := S.property.b08SubstantialEssenceIsActual x sx (I07 S x sx)
      have equal := unique x xActual sx
      exact ⟨.inl ⟨equal,sx.1⟩,.inl ⟨equal,sx.2⟩⟩
    · have sActual := S.property.b08SubstantialEssenceIsActual s ss (I07 S s ss)
      have equal := unique s sActual ss
      have link := I15ModeBearer S x s ss mx
      exact ⟨.inr (equal ▸ link.1),.inr (equal ▸ link.2)⟩
  exact ⟨g,hg,I11GivenCandidate S g hg,
    fun x hx => belongs x (I04Classification S x hx),
    fun x h => (belongs x h).2⟩

/-- Numerical indivisibility of corporeal substance is not the
    indivisibility of every object bearing a bodily predication. -/
theorem I15ScholCorporealAsSubstance (s : S.val.val.Thing)
    (hs : S.val.val.Substance s) (hbody : S.val.val.physicalBody s) :
    S.val.val.UnlimitedInKind s ∧ S.val.val.Indivisible s ∧
      ∀ a, S.val.val.AttributeOf a s → ¬ S.val.val.AttributeDivisibleInTrueConception a s :=
  ⟨(I08 S s hs).2,I13cCorporeal S s hs hbody,(fun a ha => I12 S s a hs ha)⟩

end EthicaPartI.Extended
