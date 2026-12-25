import Ethica.PartII.II46ToII49

namespace EthicaOriginalLocal

theorem ii47AdequateContentInASeenIdeaGivesKnowledge {I : Type}
    (sees refersToGod adequatelyIncludesDivineContent : I → Prop)
    (actual : ∃ i, sees i ∧ refersToGod i)
    (ii45 : ∀ i, refersToGod i → adequatelyIncludesDivineContent i) :
    ∃ i, sees i ∧ adequatelyIncludesDivineContent i := by
  obtain ⟨i,p,q⟩ := actual
  exact ⟨i,p,ii45 i q⟩

end EthicaOriginalLocal

namespace EthicaPartII.Audit

/-- A finite operation with an I.28 predecessor cannot come from an
    absolute will, understood as absence of any external determiner. -/
theorem ii48NoAbsoluteWillInAnOperativeFiniteMode
    (S : EthicaPartI.ExtendedModel) (w : S.val.val.Case) (hw : S.val.val.isCase w)
    (q : S.val.val.FiniteOperativeState w) :
    ¬ (∀ p, p ≠ q.val.1 → ¬ S.val.val.determinesThis p q.val.1 q.val.2) := by
  obtain ⟨p,diff,_,det⟩ := EthicaPartI.Extended.I28FinitePredecessor S w hw q
  exact fun absWill => absWill p.val.1 diff det

end EthicaPartII.Audit
#print axioms EthicaOriginalLocal.ii47AdequateContentInASeenIdeaGivesKnowledge
#print axioms EthicaPartII.Audit.ii48NoAbsoluteWillInAnOperativeFiniteMode
