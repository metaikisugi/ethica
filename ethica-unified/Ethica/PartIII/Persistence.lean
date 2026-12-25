import Ethica.PartIII.Conatus

namespace EthicaPartIII
open ConatusVocabulary
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M} {A : Vocabulary N}
variable (C : ConatusVocabulary A)

structure PersistenceBridges : Type where
  intrinsicTerminationAt : M.Thing → M.Time → Prop
  destructionByTime : M.Thing → M.Thing → M.Time → Prop
  b08FixedIntrinsicEndRequiresInternalDestroyer :
    ∀ x t, C.tendsToPersist x → intrinsicTerminationAt x t →
      ∃ c, C.remainsWithin c x ∧ C.destroys c x
  b08AbsentLaterNeedsDestruction :
    ∀ w t v x, M.isCase w → N.timeNoLater t v → M.existsAtTime w t x →
      ¬ M.existsAtTime w v x → ∃ c, C.destroys c x ∧ destructionByTime c x v

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : Vocabulary T.val.val} (C : ConatusVocabulary A)
variable (B : ConatusVocabulary.ConatusBridges C) (D : PersistenceBridges C)

include B
theorem III08 (x : S.val.val.Thing) (actual : S.val.val.Exists x)
    (nongod : ∀ g, S.val.val.God g → x ≠ g) :
    (∀ t, ¬ D.intrinsicTerminationAt x t) ∧
      (∀ w t v, S.val.val.isCase w → T.val.val.timeNoLater t v → S.val.val.existsAtTime w t x →
        (¬ ∃ c, ¬ C.remainsWithin c x ∧ C.destroys c x ∧ D.destructionByTime c x v) →
        S.val.val.existsAtTime w v x) := by
  constructor
  · intro t endHere
    obtain ⟨c,within,destroyer⟩ :=
      D.b08FixedIntrinsicEndRequiresInternalDestroyer x t (III06 S T C B x actual nongod) endHere
    exact III04 S T C B x c actual destroyer within
  · intro w t v hw ord here noCause
    classical
    apply Classical.byContradiction
    intro absent
    obtain ⟨c,kill,when⟩ := D.b08AbsentLaterNeedsDestruction w t v x hw ord here absent
    exact noCause ⟨c,III04 S T C B x c actual kill,kill,when⟩

end Extended
end EthicaPartIII
#print axioms EthicaPartIII.Extended.III08
