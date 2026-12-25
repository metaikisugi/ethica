import Ethica.I24cI25

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- God's causation of the positive determining factor does not by
    itself say who determines an operation; the transfer is explicit. -/
theorem I26 : S.val.val.I26Statement := by
  obtain ⟨g,hg,causes⟩ := I25 S
  have first : ∀ w x o, S.val.val.isCase w → S.val.val.DeterminateIn w x o →
      S.val.val.determinesThis g x o := by
    intro w x o hw determinate
    obtain ⟨f,actual,ne,pos,constitutes⟩ :=
      S.property.b26DeterminationHasPositiveGround g w x o hg hw determinate
    have target := S.property.b18ActualEffectInIntellectScope g f hg actual ne
    exact S.property.b26GroundCausesTransferToDetermination g f x o hg pos constitutes
      (causes f actual ne).2 (I16c1 S g hg f target)
  exact ⟨g,hg,first,fun w x o hw notDivine self => notDivine (first w x o hw self.2)⟩

theorem I27 : S.val.val.I27Statement := by
  intro g w x o hg hw fixed undone
  have given := S.property.b27DivineDeterminationIsOperative g w x o hg hw fixed
  exact undone.2 ((Core.A3 S.val).1 w g (.operation x o) given)

end EthicaPartI.Extended
