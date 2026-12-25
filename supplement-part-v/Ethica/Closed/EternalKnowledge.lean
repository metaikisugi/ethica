import Ethica.Closed.CommonUnderstanding
import Ethica.Closed.EternalMind
import Ethica.PartV.IntuitiveKnowledge

namespace EthicaClosed
open EthicaPartII EthicaPartV

/-- The same aspect relations and inferential practice apply to every
case. No eternal-aspect or contribution witness is taken as an input
to theorems V.29–31 below. -/
structure ThroughVEternalKnowledge extends ThroughVEternal where
  aspectKnowledge : AspectKnowledge toThroughVEternal.eternal
  derivation : DerivationBridges toThroughVEternal.rootII.II.val.val

namespace ThroughVEternalKnowledge

variable (F : ThroughVEternalKnowledge)
abbrev E := F.toThroughVEternal
abbrev M := F.E.rootII.I.val.val
abbrev N := F.E.rootII.II.val.val
abbrev G := F.aspectKnowledge

/-- V.23 and the exhaustion field delimit the two available
    routes. They do not yet eliminate the temporal route. -/
theorem V29RoutesFromOwnEssentialBody (h x : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (recognizes : F.G.understandsThingUnderEternity h x i) :
    F.G.throughBodilyDuration h x i ∨ F.G.throughBodilyEssence h x i := by
  obtain ⟨g,hg,_⟩ := EthicaPartI.Extended.I25 F.E.rootII.I
  obtain ⟨b,e,direct,_,aspect,eternal,essential,_⟩ := F.E.V23 h g human actual hg
  exact F.G.b29ExhaustiveConstitutiveRoutes h x b e i recognizes direct aspect eternal essential

/-- The original direction from cognition under eternity to a ground
other than present bodily duration. The exclusion and exhaustion
laws are registered supplements, not consequences of II.13 alone. -/
theorem V29 (h x : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (recognizes : F.G.understandsThingUnderEternity h x i) :
    ¬ F.G.throughBodilyDuration h x i ∧ F.G.throughBodilyEssence h x i := by
  have noDuration := F.G.b29TemporalGroundAloneCannotExplainThisNecessity h x i recognizes
  exact ⟨noDuration,(F.V29RoutesFromOwnEssentialBody h x i human actual recognizes).resolve_left noDuration⟩

/-- Actual immanent dependence of the mind and its own body precedes
    any assertion that the mind recognizes that dependence. -/
theorem V30DependenceOfMindAndItsBody (h b : F.M.Thing)
    (human : F.N.human h) (currentMind : F.M.Exists h)
    (direct : F.N.directMindObject h b) :
    ∃ g, F.M.God g ∧ F.M.Exists b ∧ F.M.InGod g h ∧
      F.M.ConceivedThroughGod g h ∧ F.M.InGod g b ∧ F.M.ConceivedThroughGod g b := by
  obtain ⟨g,hg,_,conception,_⟩ := EthicaPartI.Extended.I15 F.E.rootII.I
  obtain ⟨c,_,_,finite,_,_,_,unique,_⟩ :=
    F.E.constitutionLayer.II13 h g human currentMind hg
  have actualBody : F.M.Exists b := (unique b direct).symm ▸ finite.1
  obtain ⟨inGod,through⟩ := conception h currentMind
  obtain ⟨bodyInGod,bodyThrough⟩ := conception b actualBody
  exact ⟨g,hg,actualBody,inGod,through,bodyInGod,bodyThrough⟩

/-- Both acts of recognition concern this mind and its own direct
body. A deity known through the bodily idea is also the one in and
through whom the mind knows itself. -/
theorem V30 (h b : F.M.Thing) (i j : F.M.Idea)
    (human : F.N.human h) (currentMind : F.M.Exists h)
    (direct : F.N.directMindObject h b)
    (recognizesSelf : F.G.understandsThingUnderEternity h h j)
    (recognizesBody : F.G.understandsThingUnderEternity h b i) :
    ∃ g, F.M.God g ∧ F.G.knowsGodThrough h g i ∧ F.G.knowsInGodAndThrough h g i := by
  have scope := (F.V29 h b i human currentMind recognizesBody).2
  obtain ⟨g,hg,_,inGod,through,_,bodyThrough⟩ := F.V30DependenceOfMindAndItsBody h b human currentMind direct
  exact ⟨g,hg,F.G.b30RecognizingDivineDependenceInSameIdea h b g i j hg
    recognizesSelf recognizesBody scope inGod through bodyThrough⟩

/-- A single adequate and accessible seed yields an adequate,
    accessible conclusion when the actual derivation is supplied.
    The explanatory sufficiency of the mind is a different claim. -/
theorem V31AdequacyFromSingletonDerivation
    (h : F.M.Thing) (seed q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seen : F.N.perceivesOccurrenceIdea h seed) (adequate : F.N.AdequateIdea seed)
    (step : F.derivation.followsInMind [seed] q h) :
    F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q := by
  apply F.E.constitutionLayer.II40 F.derivation h [seed] q human actual step
  intro i mem
  have eq := List.mem_singleton.mp mem
  subst i
  exact ⟨seen,adequate⟩

/-- The verified middle of the original V.31 argument. Adequacy of
the starting ideas remains an explicit hypothesis: the current II.46
produces an adequate feature idea, not identity with the exact token
of divine knowledge used by this argument. The formal-cause claim
is not asserted here. -/
theorem V31AdequateDerivation
    (h b : F.M.Thing) (start self result : F.M.Idea) (ps : List F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (direct : F.N.directMindObject h b)
    (recognizesSelf : F.G.understandsThingUnderEternity h h self)
    (recognizesBody : F.G.understandsThingUnderEternity h b start)
    (step : F.derivation.followsInMind ps result h) (starting : start ∈ ps)
    (prem : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p) :
    ∃ g, F.M.God g ∧ F.G.knowsGodThrough h g start ∧
      F.G.throughBodilyEssence h b start ∧ F.N.AdequateIdea start ∧ F.N.AdequateIdea result := by
  obtain ⟨g,hg,known,_⟩ := F.V30 h b start self human actual direct
    recognizesSelf recognizesBody
  obtain ⟨_,adeq⟩ := F.E.constitutionLayer.II40 F.derivation h ps result human actual step prem
  exact ⟨g,hg,known,(F.V29 h b start human actual recognizesBody).2,(prem start starting).2,adeq⟩

end ThroughVEternalKnowledge
end EthicaClosed

#print axioms EthicaClosed.ThroughVEternalKnowledge.V29
#print axioms EthicaClosed.ThroughVEternalKnowledge.V30
#print axioms EthicaClosed.ThroughVEternalKnowledge.V31AdequateDerivation
