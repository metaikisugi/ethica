import Ethica.Closed.DivineFeatureOccurrenceModel

namespace EthicaClosed.Audit
open EthicaPartI EthicaPartI.Audit EthicaPartII EthicaPartII.Audit EthicaPartV

def featureEternalAspect : EternalAspect featureEpisode where
  necessityAspectOf i b := featureBase.ideatum i = .essence b
  eternallyConceived i := ∃ b, featureBase.ideatum i = .essence b
  contributesToMindEssence i h :=
    ∃ b, featureEpisode.directMindObject h b ∧ featureBase.ideatum i = .essence b
  mentallyLastsAt h t := featureBase.existsAtTime false t h
  personalMemoryAt h t := featureBase.existsAtTime false t h
  b22ProjectBodilyEssenceFromWhole := by
    intro g b whole hg _ _ _ _ _
    have ne := (occurrenceIdeaHasThoughtAttribute (Sum.inr b)).1
    exact ⟨Sum.inr b,rfl,.inr ⟨ne,hg.1.1⟩,rfl,⟨b,rfl⟩⟩
  b23SameDirectBodySuppliesEssentialAspect _ b _ direct tag _ := ⟨b,direct,tag⟩

private def featureUnderEternity (h x : Nat) (i : IdeaCoordinate) : Prop :=
  h = 3 ∧ ((x = 3 ∧ i = Sum.inl 3) ∨ (x = 4 ∧ i = Sum.inr 4))

private def featureRecognizesDependence (h g : Nat) (i : IdeaCoordinate) : Prop :=
  featureBase.InGod g h ∧ featureBase.ConceivedThroughGod g h ∧
  ∃ x, featureUnderEternity h x i ∧ featureBase.ConceivedThroughGod g x

def featureAspectKnowledge : AspectKnowledge featureEternalAspect where
  understandsThingUnderEternity := featureUnderEternity
  throughBodilyDuration _ _ _ := False
  throughBodilyEssence := featureUnderEternity
  knowsGodThrough := featureRecognizesDependence
  knowsInGodAndThrough := featureRecognizesDependence
  b29TemporalGroundAloneCannotExplainThisNecessity _ _ _ _ temporal := temporal
  b29ExhaustiveConstitutiveRoutes _ _ _ _ _ sees _ _ _ _ := .inr sees
  b30RecognizingDivineDependenceInSameIdea _ b _ _ _ _ _ body _ inh cH cB :=
    ⟨⟨inh,cH,b,body,cB⟩,⟨inh,cH,b,body,cB⟩⟩

/-- Test the scoped V.29–30 premises on the same mind and body as the
II.47 projection, with the body-essence idea still literally tagged.
This uses V.29 and the V.30 bridge; the global wrapper additionally
constructs the inputs by the complete earlier Part I theorems. -/
theorem featureScopedDivineRecognition :
    featureAspectKnowledge.knowsGodThrough (3 : Nat) (0 : Nat) (Sum.inr 4) ∧
    ¬ featureAspectKnowledge.throughBodilyDuration (3 : Nat) (4 : Nat) (Sum.inr 4) ∧
    featureEternalAspect.contributesToMindEssence (Sum.inr 4) (3 : Nat) ∧
    ¬ featureEternalAspect.personalMemoryAt (3 : Nat) true := by
  have hg : featureBase.God (0 : Nat) := mixedGodAt (O := Bool)
  have db : featureEpisode.directMindObject (3 : Nat) (4 : Nat) := ⟨rfl,rfl⟩
  have mind : featureAspectKnowledge.understandsThingUnderEternity (3 : Nat) (3 : Nat) (Sum.inl 3) :=
    ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  have body : featureAspectKnowledge.understandsThingUnderEternity (3 : Nat) (4 : Nat) (Sum.inr 4) :=
    ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  have contributes :=
    featureEternalAspect.b23SameDirectBodySuppliesEssentialAspect (3 : Nat) (4 : Nat) (Sum.inr 4) db rfl rfl
  have scope := EthicaPartV.V29 featureAspectKnowledge (3 : Nat) (4 : Nat) (4 : Nat)
    (Sum.inr 4) (Sum.inr 4) body db rfl ⟨(4 : Nat),rfl⟩ contributes
  have ih : featureBase.InGod (0 : Nat) (3 : Nat) := .inr ⟨by decide,rfl⟩
  have ch : featureBase.ConceivedThroughGod (0 : Nat) (3 : Nat) := .inr (.inl ⟨by decide,rfl⟩)
  have cb : featureBase.ConceivedThroughGod (0 : Nat) (4 : Nat) := .inr (.inl ⟨by decide,rfl⟩)
  have known := featureAspectKnowledge.b30RecognizingDivineDependenceInSameIdea
    (3 : Nat) (4 : Nat) (0 : Nat) (Sum.inr 4) (Sum.inl 3) hg mind body scope.2 ih ch cb
  exact ⟨known.1,scope.1,contributes,fun h => h.elim (by decide) (by decide)⟩

/-- Under this witness, actual divine recognition uses the very seed
identified by the feature projection. No fresh choice of seed enters. -/
theorem featureRecognitionAndAdequateCauseUseSameSeed :
    ∃ k q, featureNotion.isIdeaOfFeature k (featureDivineKnowledge.divineEssenceFeature (0 : Nat)) ∧
      featureAspectKnowledge.knowsGodThrough (3 : Nat) (0 : Nat) k ∧
      featureEpisode.AdequateIdea k ∧ featureDerivation.followsInMind [k] q (3 : Nat) ∧
      featureBase.ideatum q = .essence (6 : Nat) ∧
      featureEpisode.AdequateIdea q ∧
      featureAffect.AdequateCause (3 : Nat) (featureEpisode.ideaMode q) := by
  obtain ⟨k,q,kf,seen,ka,step,ne,qt,qa,cause⟩ :=
    featureSameSeedAdequatelyCausesSingularConclusion
  have eq : k = (Sum.inr 4 : IdeaCoordinate) := kf.1
  subst k
  exact ⟨Sum.inr 4,q,kf,featureScopedDivineRecognition.1,ka,step,qt,qa,cause⟩

end EthicaClosed.Audit

#print axioms EthicaClosed.Audit.featureScopedDivineRecognition
#print axioms EthicaClosed.Audit.featureRecognitionAndAdequateCauseUseSameSeed
