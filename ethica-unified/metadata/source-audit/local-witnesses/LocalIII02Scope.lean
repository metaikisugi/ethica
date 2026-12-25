import Ethica.Closed.CrossAttributeScope

namespace EthicaOriginalLocal
open EthicaClosed.CrossAttributeAudit

/-- Divine formal qualification is exclusive even with each cross
    transition admitted between the specifically distinct finite
    event tokens, unless qualification-transfer is required. -/
theorem iii02ExclusiveFormalQualificationNeedNotExcludeFiniteCrossing :
    changesWithin bodyIn bodyOut ∧ changesWithin thoughtIn thoughtOut ∧
    representedState bodyIn = representedState thoughtIn ∧
    representedState bodyOut = representedState thoughtOut ∧
    (∀ a, formalOf thoughtOut a ↔ a = true) ∧
    (∀ a, formalOf bodyOut a ↔ a = false) ∧
    allowsTransition true true bodyIn thoughtOut ∧
    allowsTransition true true thoughtIn bodyOut := by
  obtain ⟨b,t,x,y,_,_,_,_,_⟩ := twoRegistersHaveAPositiveCommonRepresentation
  exact ⟨b,t,x,y,fun _ => Iff.rfl,fun _ => Iff.rfl,.inr (.inl ⟨rfl,rfl,rfl⟩),
    .inr (.inr ⟨rfl,rfl,rfl⟩)⟩

end EthicaOriginalLocal
#print axioms EthicaOriginalLocal.iii02ExclusiveFormalQualificationNeedNotExcludeFiniteCrossing
