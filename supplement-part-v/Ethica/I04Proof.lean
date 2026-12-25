import Ethica.BridgeAxioms

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- I.4, first sentence: A1 gives an inherence dichotomy, while D3 and
    D5 also require conceptual conditions. The two transitions are named. -/
theorem I04Classification (x : S.val.val.Thing) (hx : S.val.val.Exists x) :
    S.val.val.SubstanceOrMode x := by
  rcases Core.A1 S.val x hx with hs | ⟨y,ne,hy⟩
  · exact .inl ⟨hs,S.property.b04SelfInherenceIsSelfConception x hx hs⟩
  · exact .inr ((Core.D5 S.val x).mpr
      (S.property.b04OtherInherenceYieldsAConception x y hx ne hy))

private theorem agrees_when_no_contrast {A : Type u} {p q : A → Prop}
    (n : ¬ ∃ a, (p a ∧ ¬ q a) ∨ (q a ∧ ¬ p a)) (a : A) : p a ↔ q a := by
  classical
  constructor
  · intro hp
    apply Classical.byContradiction
    intro hq
    exact n ⟨a,.inl ⟨hp,hq⟩⟩
  · intro hq
    apply Classical.byContradiction
    intro hp
    exact n ⟨a,.inr ⟨hq,hp⟩⟩

/-- I.4, second sentence: D4 is the Profile’s AttributeOf field, not
    a principle that sufficient distinctions exhaust numerical identity. -/
theorem I04 : S.val.val.I04Statement := by
  classical
  intro x y hx hy ne
  apply Classical.byContradiction
  intro absent
  have ha : ¬ S.val.val.AttributeContrast x y := fun h => absent (.inl h)
  have hm : ¬ S.val.val.AffectionContrast x y := fun h => absent (.inr h)
  have ag := agrees_when_no_contrast ha
  have aff : ∀ r m s, S.val.val.AffectionProfile x r m s ↔
      S.val.val.AffectionProfile y r m s := by
    intro r m s
    apply agrees_when_no_contrast (A := Unit)
      (p := fun _ => S.val.val.AffectionProfile x r m s)
      (q := fun _ => S.val.val.AffectionProfile y r m s) ?_ ()
    rintro ⟨_,h⟩
    exact hm ⟨r,m,s,h⟩
  exact ne (S.property.b04ProfilesSeparate x y hx hy
    (I04Classification S x hx) (I04Classification S y hy) ag aff)

end EthicaPartI.Extended

namespace EthicaPartI.Audit
variable (M : EthicaPartI)

/-- Converse test: given I.4, the extensional identity bridge follows.
    Classification is not required for this direction. -/
theorem i04ImpliesProfileSeparation (h : M.I04Statement)
    (x y : M.Thing) (hx : M.Exists x) (hy : M.Exists y)
    (ag : ∀ a, M.AttributeProfile x a ↔ M.AttributeProfile y a)
    (fg : ∀ r m s, M.AffectionProfile x r m s ↔ M.AffectionProfile y r m s) :
    x = y := by
  classical
  apply Classical.byContradiction
  intro ne
  rcases h x y hx hy ne with ⟨a,h | h⟩ | ⟨r,m,s,h | h⟩
  · exact h.2 ((ag a).mp h.1)
  · exact h.2 ((ag a).mpr h.1)
  · exact h.2 ((fg r m s).mp h.1)
  · exact h.2 ((fg r m s).mpr h.1)

end EthicaPartI.Audit
