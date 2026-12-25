import Ethica.Closed.CausalNecessityAndEternityAudit

namespace EthicaClosed.ThroughVEternalKnowledge
open EthicaPartII
variable (F : ThroughVEternalKnowledge)

/-- I.25 gives the cause of the finite essence, and II.8 gives
objective inclusion in the stated comprehensive idea. This route
does not use finite joy or divine love, or a restriction of activity. -/
theorem V36EssenceInclusionBeforeLoveRestriction
    (B : ContainmentBridges F.N) (g x : F.M.Thing) (j q : F.M.Idea)
    (hg : F.M.God g) (finite : F.M.FiniteDeterminate x)
    (whole : F.N.comprehensiveIdeaOf j g)
    (root : F.M.ideatum j = .existence g) (essence : F.M.ideatum q = .essence x) :
    F.M.causes g (.essence x) ∧ F.M.dependsForKnowledge (.essence x) g ∧ F.N.objectiveIncludedIn q j := by
  let S := F.E.rootII.I
  let T := F.E.rootII.II
  obtain ⟨z,hz,produce⟩ := EthicaPartI.Extended.I25 S
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 S
  have ac := S.property.b13ActualCaseAdmissible
  have same : z = g :=
    (unique z (EthicaPartI.Extended.I11GivenCandidate S z hz _ ac) hz.1).trans
      (unique g (EthicaPartI.Extended.I11GivenCandidate S g hg _ ac) hg.1).symm
  subst z
  have cause := (produce x finite.1 (F.V36SameGodForFiniteDependence x g finite hg).1).2
  have contained := (B.b08FormalEssenceContainmentMatchesEssentialProduction g x hg).mp cause
  exact ⟨cause,(EthicaPartI.Core.A4 S.val g (.essence x) cause).1,
    (EthicaPartII.Extended.II08Conditional S T B g x j q hg whole root essence).mp contained⟩
end EthicaClosed.ThroughVEternalKnowledge

#print axioms EthicaClosed.ThroughVEternalKnowledge.V36EssenceInclusionBeforeLoveRestriction
