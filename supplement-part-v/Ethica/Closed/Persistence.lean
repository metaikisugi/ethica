import Ethica.Closed.PartII
import Ethica.PartIII.Persistence

namespace EthicaClosed

/-- The same supplemented vocabulary and rules serve III.4–8.
The finite-singular case is selected by the antecedent read in
III.6's demonstration, rather than a per-theorem "not God" input. -/
structure ThroughIIIPersistence extends ThroughII where
  affect : EthicaPartIII.Vocabulary toThroughII.II.val.val
  conatus : EthicaPartIII.ConatusVocabulary affect
  conatusLaws : EthicaPartIII.ConatusVocabulary.ConatusBridges conatus
  duration : EthicaPartIII.PersistenceBridges conatus

namespace ThroughIIIPersistence
variable (F : ThroughIIIPersistence)

theorem finiteIndividualIsNotGod (x : F.toThroughII.I.val.val.Thing)
    (finite : F.toThroughII.I.val.val.FiniteDeterminate x) :
    ∀ g, F.toThroughII.I.val.val.God g → x ≠ g := by
  intro g god eq
  obtain ⟨k,limit⟩ := finite.2.2
  exact (EthicaPartI.Extended.I08 F.toThroughII.I g god.1).2 k (eq ▸ limit)

theorem III04 (x c : F.toThroughII.I.val.val.Thing)
    (actual : F.toThroughII.I.val.val.Exists x) (kill : F.conatus.destroys c x) :
    ¬ F.conatus.remainsWithin c x :=
  EthicaPartIII.Extended.III04 F.toThroughII.I F.toThroughII.II
    F.conatus F.conatusLaws x c actual kill

theorem III05 (x y : F.toThroughII.I.val.val.Thing) (kill : F.conatus.destroys x y) :
    F.conatus.Contraries x y :=
  EthicaPartIII.Extended.III05 F.toThroughII.I F.toThroughII.II F.conatus F.conatusLaws x y kill

theorem III06 (x : F.toThroughII.I.val.val.Thing) (finite : F.toThroughII.I.val.val.FiniteDeterminate x) :
    F.conatus.tendsToPersist x :=
  EthicaPartIII.Extended.III06 F.toThroughII.I F.toThroughII.II
    F.conatus F.conatusLaws x finite.1 (F.finiteIndividualIsNotGod x finite)

theorem III07 (x : F.toThroughII.I.val.val.Thing) (finite : F.toThroughII.I.val.val.FiniteDeterminate x) :
    F.conatus.SameOperativeProfile x ∧
      ∃ y, F.conatus.effectOfActualEssence x y ∧ F.conatus.effectOfPersistence x y :=
  EthicaPartIII.Extended.III07 F.toThroughII.I F.toThroughII.II
    F.conatus F.conatusLaws x finite.1 (F.finiteIndividualIsNotGod x finite)

theorem III08 (x : F.toThroughII.I.val.val.Thing) (finite : F.toThroughII.I.val.val.FiniteDeterminate x) :
    (∀ t, ¬ F.duration.intrinsicTerminationAt x t) ∧
      (∀ w t v, F.toThroughII.I.val.val.isCase w →
        F.toThroughII.II.val.val.timeNoLater t v → F.toThroughII.I.val.val.existsAtTime w t x →
        (¬ ∃ c, ¬ F.conatus.remainsWithin c x ∧ F.conatus.destroys c x ∧ F.duration.destructionByTime c x v) →
        F.toThroughII.I.val.val.existsAtTime w v x) :=
  EthicaPartIII.Extended.III08 F.toThroughII.I F.toThroughII.II
    F.conatus F.conatusLaws F.duration x finite.1 (F.finiteIndividualIsNotGod x finite)

end ThroughIIIPersistence
end EthicaClosed
#print axioms EthicaClosed.ThroughIIIPersistence.III04
#print axioms EthicaClosed.ThroughIIIPersistence.III05
#print axioms EthicaClosed.ThroughIIIPersistence.III06
#print axioms EthicaClosed.ThroughIIIPersistence.III07
#print axioms EthicaClosed.ThroughIIIPersistence.III08
