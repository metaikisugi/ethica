import Ethica.I21I22Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- Repair lemma: local production and eternality do not by themselves
    provide a root. The induction and the edge-composition premises are
    explicit; neither is a theorem of I.22. -/
theorem I23RootByWellFoundedDescent (g : S.val.val.Thing) (a : S.val.val.Attribute)
    (hg : S.val.val.God g) (ha : S.val.val.AttributeOf a g) (x : S.val.val.Thing) :
    S.val.val.ofAttribute x a → S.val.val.StableInfiniteEffect x →
      S.val.val.AbsoluteRootRoute a x := by
  refine (S.property.b23PredecessorsWellFounded g a hg ha).induction (C := fun z => S.val.val.ofAttribute z a → S.val.val.StableInfiniteEffect z → S.val.val.AbsoluteRootRoute a z) x ?_
  intro y earlier assigned stable
  rcases S.property.b23ExplanatoryAttributeHasLocalSource g a y hg ha ((I19 S g hg).2 a ha)
    assigned stable with direct | ⟨p,edge⟩
  · exact .inl direct
  · rcases earlier p edge edge.1 edge.2.1 with root | ⟨r,ar,rs,dr,mr⟩
    · exact .inr ⟨p,edge.1,I21 S g a p hg ha root,root,edge.2.2⟩
    · exact .inr ⟨r,ar,rs,dr,
        S.property.b23CompositionPreservesAttributeGrounding a r p y rs edge.2.1 stable mr edge.2.2⟩

theorem I23 : S.val.val.I23Statement := by
  obtain ⟨g,hg,_,things,concepts⟩ := I15 S
  refine ⟨g,hg,?_⟩
  intro x mode stable
  have active : S.val.val.Exists x :=
    stable.2.2 S.val.val.actualCase S.property.b13ActualCaseAdmissible
  obtain ⟨a,attr,assigned⟩ :=
    S.property.b23StableModeHasExplanatoryAttribute g x hg mode stable
      (things x active).1 (concepts x (.inr mode))
  exact ⟨a,attr,assigned,I23RootByWellFoundedDescent S g a hg attr x assigned stable⟩

/-- I.22 validates the modal status of an already connected mediated
    consequence; it does not prove that the connection exists. -/
theorem I23CheckMediatedRoute (g : S.val.val.Thing) (a : S.val.val.Attribute)
    (r x : S.val.val.Thing) (hg : S.val.val.God g) (ha : S.val.val.AttributeOf a g)
    (assigned : S.val.val.ofAttribute r a) (direct : S.val.val.followsDirectFromAttribute a r)
    (under : S.val.val.followsUnderModification a r x) :
    S.val.val.StableInfiniteEffect x :=
  I22 S g a r x hg ha assigned (I21 S g a r hg ha direct) under

end EthicaPartI.Extended
