import Ethica.Closed.FormalIdeas

namespace EthicaClosed.ThroughII
open EthicaPartII
variable (F : ThroughII)

/-- On the fixed-content reading of II.4, the coverage premise
    from I.18 is exactly coverage of actual nondivine bodies
    and modes by this idea. II.3 guarantees the token, not this
    coverage without the range and content assumptions. -/
theorem II04ActualContentIffIntellectScope (g : F.M.Thing) (hg : F.M.God g)
    (r : F.M.Idea) (root : F.N.comprehensiveIdeaOf r g) (x : F.M.Thing)
    (ne : x ≠ g) :
    F.N.comprehensiveContent r x ↔ F.M.inIntellectScope x := by
  have profile := F.II04FixedContent g hg r root x
  exact ⟨fun content => ((profile.mp content).resolve_left ne).1,
    fun scope => profile.mpr (.inr ⟨scope,(EthicaPartI.Extended.I16 F.I g hg).1 x scope⟩)⟩

end EthicaClosed.ThroughII

namespace EthicaClosed.ThroughII
open EthicaPartII
variable (F : ThroughII)

/-- Token identity follows if equal content forces equal formal modes
    and the existing assignment of modes separates those candidates.
    This separates the two tasks of the unrestricted B04 identity step. -/
theorem II04SameTokenViaFormalMode (g : F.M.Thing) (hg : F.M.God g)
    (i j : F.M.Idea) (hi : F.N.comprehensiveIdeaOf i g) (hj : F.N.comprehensiveIdeaOf j g)
    (sameMode : (∀ y, F.N.comprehensiveContent i y ↔ F.N.comprehensiveContent j y) →
      F.N.ideaMode i = F.N.ideaMode j)
    (separate : F.N.ideaMode i = F.N.ideaMode j → i = j) : i = j :=
  separate (sameMode fun y =>
    (F.II04FixedContent g hg i hi y).trans (F.II04FixedContent g hg j hj y).symm)

end EthicaClosed.ThroughII
