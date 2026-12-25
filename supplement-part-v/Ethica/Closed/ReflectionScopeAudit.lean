import Ethica.Closed.RationalCertainty
import Ethica.Closed.ReflexiveThought

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : EthicaClosed.ThroughIIConstitution)

/-- II.11c transports the already-reflected idea in the same perspective.
It does not supply its perspective. The bridge is applied to this one
specified pair of ideas, before II.34 proves truth in that perspective. -/
theorem II43CertaintyForIdentifiedReflection (R : TruthBridges F.N)
    (C : ReflectedCertaintyLaws F R) (h : F.M.Thing) (i k : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seen : F.N.perceivesOccurrenceIdea h i) (truth : F.M.isTrueIdea i)
    (here : C.hasTruthInThisPerspective h i)
    (reflected : F.M.ideatum k = .existence (F.N.ideaMode i))
    (finite : F.M.FiniteDeterminate (F.N.ideaMode k)) :
    C.certainOf h i ∧ F.N.perceivesOccurrenceIdea h k ∧
      F.N.AdequateIdea k ∧ F.M.isTrueIdea k := by
  have perspective := (Extended.II11c F.toThroughII.I F.toThroughII.II
    F.humanOrigin F.constitution F.partInIntellect h human actual).2
  obtain ⟨adequate,localAdequacy⟩ := C.trueInUsIsAdequate h i seen truth here
  obtain ⟨qua,ka,kHere⟩ := C.appropriateReflectionSharesScopeAndAdequacy h i k
    ((perspective i).mpr seen) adequate localAdequacy reflected finite
  have perceive := (perspective k).mp qua
  have kt := F.II34 R h k human actual perceive ka kHere
  exact ⟨C.accessibleTrueReflectionGivesCertainty h i k reflected perceive ka kt,perceive,ka,kt⟩

/-- For a true primary idea, II.20 constructs the very reflection
to which the II.43 route is applied. This is not a claim that an
arbitrary true idea is primary or that sharing formal cause preserves
the finite perspective. -/
theorem II43ForPrimaryViaII20 (R : TruthBridges F.N) (C : ReflectedCertaintyLaws F R)
    (L : ReflectionLayer F) (h g b : F.M.Thing) (j : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (primary : F.N.primaryIdeaFor j h) (tag : F.M.ideatum j = .existence b)
    (finite : F.M.FiniteDeterminate b) (seen : F.N.perceivesOccurrenceIdea h j)
    (truth : F.M.isTrueIdea j) (here : C.hasTruthInThisPerspective h j) :
    C.certainOf h j ∧ ∃ k a, F.M.ideatum k = .existence (F.N.ideaMode j) ∧
      F.M.InGod g (F.N.ideaMode k) ∧ F.M.thoughtAttribute a ∧
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode j) ∧
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode k) ∧
      F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k ∧ F.M.isTrueIdea k := by
  obtain ⟨k,a,reflected,_,inGod,thought,reasonsJ,reasonsK,_⟩ :=
    F.II20ForChosenBody L h g b j human hg primary tag finite
  have jFinite := F.finiteIdeas.b09ActualSingularIdeaHasFiniteFormalMode j ⟨b,tag,finite⟩
  have kFinite := F.finiteIdeas.b09ActualSingularIdeaHasFiniteFormalMode k
    ⟨F.N.ideaMode j,reflected,jFinite⟩
  obtain ⟨certain,perceived,ka,kt⟩ :=
    F.II43CertaintyForIdentifiedReflection R C h j k human actual seen truth here reflected kFinite
  exact ⟨certain,k,a,reflected,inGod,thought,reasonsJ,reasonsK,perceived,ka,kt⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.II43CertaintyForIdentifiedReflection
#print axioms EthicaClosed.ThroughIIConstitution.II43ForPrimaryViaII20
