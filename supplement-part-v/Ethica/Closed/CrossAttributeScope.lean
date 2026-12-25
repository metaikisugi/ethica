import Ethica.PartIII.Agency

namespace EthicaClosed

/-- Local inference at one bodily mode and one thinking mode.
The shared model establishes exclusive formal attribution via
II.5 and II.6; interpreting cross-determination as attribution
to the actor's attribute is a separate premise in each direction. -/
theorem crossAttributeExclusion {Attr : Type u}
    (bodyAttr thoughtAttr : Attr) (different : thoughtAttr ≠ bodyAttr)
    (formalOfThought formalOfBody : Attr → Prop) (bodyToThought thoughtToBody : Prop)
    (thoughtExclusive : ∀ a, formalOfThought a → a = thoughtAttr)
    (bodyExcludesOther : ∀ a, a ≠ bodyAttr → ¬ formalOfBody a)
    (bodyTransfer : bodyToThought → formalOfThought bodyAttr)
    (thoughtTransfer : thoughtToBody → formalOfBody thoughtAttr) :
    ¬ bodyToThought ∧ ¬ thoughtToBody :=
  ⟨fun edge => different (thoughtExclusive bodyAttr (bodyTransfer edge)).symm,
    fun edge => bodyExcludesOther thoughtAttr different (thoughtTransfer edge)⟩

namespace CrossAttributeAudit

abbrev ModalEvent := Sum Bool Bool

def representedState : ModalEvent → Bool := Sum.elim id id
def attributeOf : ModalEvent → Bool := Sum.elim (fun _ => false) (fun _ => true)
def formalOf (event : ModalEvent) (attr : Bool) : Prop := attr = attributeOf event

/-- A nonempty change in each register, retaining correspondence of
represented states without identifying the formal event tokens. -/
def changesWithin (x y : ModalEvent) : Prop :=
  attributeOf x = attributeOf y ∧ representedState x = false ∧ representedState y = true

abbrev bodyIn : ModalEvent := .inl false
abbrev bodyOut : ModalEvent := .inl true
abbrev thoughtIn : ModalEvent := .inr false
abbrev thoughtOut : ModalEvent := .inr true

theorem twoRegistersHaveAPositiveCommonRepresentation :
    changesWithin bodyIn bodyOut ∧ changesWithin thoughtIn thoughtOut ∧
    representedState bodyIn = representedState thoughtIn ∧
    representedState bodyOut = representedState thoughtOut ∧
    bodyOut ≠ thoughtOut ∧
    formalOf bodyOut false ∧ formalOf thoughtOut true ∧
    ¬ changesWithin bodyIn thoughtOut ∧ ¬ changesWithin thoughtIn bodyOut := by
  have noForward : changesWithin bodyIn thoughtOut → formalOf thoughtOut false :=
    fun h => h.1
  have noReverse : changesWithin thoughtIn bodyOut → formalOf bodyOut true :=
    fun h => h.1
  exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,by decide,rfl,rfl,
    crossAttributeExclusion false true (by decide) (formalOf thoughtOut) (formalOf bodyOut) _ _
      (fun _ path => path) (fun _ ne path => ne path) noForward noReverse⟩

/-- Admitting an external cross-edge does not alter formal
attribution or parallel represented states. The respective
bridge, not attribute difference alone, rules it out. Both
directions can be varied independently in this test. -/
def allowsTransition (extraForward extraReverse : Bool) (x y : ModalEvent) : Prop :=
  changesWithin x y ∨
    (extraForward = true ∧ x = bodyIn ∧ y = thoughtOut) ∨
    (extraReverse = true ∧ x = thoughtIn ∧ y = bodyOut)

theorem crossTransfersAreSeparatelyNeeded :
    allowsTransition true false bodyIn thoughtOut ∧
    ¬ allowsTransition true false thoughtIn bodyOut ∧
    allowsTransition false true thoughtIn bodyOut ∧
    ¬ allowsTransition false true bodyIn thoughtOut ∧
    ¬ formalOf thoughtOut false ∧ ¬ formalOf bodyOut true := by
  refine ⟨.inr (.inl ⟨rfl,rfl,rfl⟩),?_,.inr (.inr ⟨rfl,rfl,rfl⟩),?_,?_,?_⟩
  · rintro (h | h | h)
    · exact Bool.noConfusion h.1
    · exact Sum.noConfusion h.2.1
    · exact Bool.noConfusion h.1
  · rintro (h | h | h)
    · exact Bool.noConfusion h.1
    · exact Bool.noConfusion h.1
    · exact Sum.noConfusion h.2.1
  · intro eq; exact Bool.noConfusion eq
  · intro eq; exact Bool.noConfusion eq

end CrossAttributeAudit
end EthicaClosed

#print axioms EthicaClosed.crossAttributeExclusion
#print axioms EthicaClosed.CrossAttributeAudit.twoRegistersHaveAPositiveCommonRepresentation
#print axioms EthicaClosed.CrossAttributeAudit.crossTransfersAreSeparatelyNeeded
