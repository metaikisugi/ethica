import Ethica.Closed.SharedUsefulness

namespace EthicaClosed.ThroughIVAgency

variable (F : ThroughIVAgency)

/-- A physical episode belongs to the direct bodily object, not to
the existence of the mind associated with that body. -/
structure BodilyEffectWitness (h b x : F.M.Thing) (o : F.M.Operation) : Prop where
  ownBody : F.N.directMindObject h b
  body : F.N.Body b
  sourceBody : F.N.Body x
  occurs : F.N.objectOccurrence b o
  source : F.M.causes x (.operation b o)

/-- II.2 and the modal status of both bodies yield an actual common
attribute. This statement does not convert commonality into sameness
of operative nature, usefulness or a cause of the mind's existence. -/
theorem IV29BodilyEffectCommonAttribute
    (g h b x : F.M.Thing) (o : F.M.Operation)
    (hg : F.M.God g) (p : F.BodilyEffectWitness h b x o)
    (bodyExtended : F.N.particularExtension b) (sourceExtended : F.N.particularExtension x) :
    ∃ a, F.M.AttributeOf a g ∧ F.N.extendsAttribute a ∧
      F.M.ofAttribute b a ∧ F.M.ofAttribute x a ∧
      F.N.directMindObject h b ∧ F.N.objectOccurrence b o ∧
      F.M.causes x (.operation b o) := by
  obtain ⟨a, ga, ext, extended⟩ :=
    EthicaPartII.Extended.II02 F.V.core.toThroughII.I F.V.core.toThroughII.II g hg
  exact ⟨a,ga,ext,extended b bodyExtended,
    extended x sourceExtended,p.ownBody,p.occurs,p.source⟩

/-- Every covered evaluation must exhibit an actual, properly typed
bodily operation. The target x of the evaluation is kept as the
source designated by the witness. No field asserts that x explains
the mind, or that sharing extension suffices for positive agreement. -/
structure BodilyEvaluations where
  covered : F.M.Thing → F.M.Thing → Prop
  witnessed :
    ∀ h x, covered h x → ∃ b o, F.BodilyEffectWitness h b x o ∧
      F.N.particularExtension b ∧ F.N.particularExtension x

theorem IV29ForCoveredEvaluations (J : F.BodilyEvaluations)
    (g h x : F.M.Thing) (hg : F.M.God g) (judged : J.covered h x) :
    ∃ b o a, F.M.AttributeOf a g ∧ F.N.extendsAttribute a ∧
      F.M.ofAttribute b a ∧ F.M.ofAttribute x a ∧
      F.N.directMindObject h b ∧ F.N.objectOccurrence b o ∧
      F.M.causes x (.operation b o) := by
  obtain ⟨b,o,hit,hb,hx⟩ := J.witnessed h x judged
  obtain ⟨a,facts⟩ := F.IV29BodilyEffectCommonAttribute g h b x o hg hit hb hx
  exact ⟨b,o,a,facts⟩

/-- To use III.4–5 on a bodily operation, the destructive edge
must be to that actual body. Sharing an attribute and being a
cause of the operation do not themselves supply that edge. -/
def DestructiveBodilyEpisode (h b x : F.M.Thing) (o : F.M.Operation) : Prop :=
  F.BodilyEffectWitness h b x o ∧ F.V.effort.destroys x b

theorem IV30DestructiveBodyEpisode (h b x : F.M.Thing) (o : F.M.Operation)
    (actual : F.M.Exists b) (episode : F.DestructiveBodilyEpisode h b x o) :
    ¬ F.V.effort.remainsWithin x b ∧ F.V.effort.Contraries x b :=
  ⟨F.V.core.III04 b x actual episode.2,F.V.core.III05 x b episode.2⟩


/-- Local IV.31 route. The source's own conatus is not yet utility
for another. The transfer and verified attribution must refer to
this body, source, and operation. This does not identify the
disputed axiom of IV.31 or prove the converse. -/
theorem IV31GoodFromWitnessedTransfer
    (serves : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Operation → Prop)
    (h b x : F.M.Thing) (o : F.M.Operation)
    (finite : F.M.FiniteDeterminate x) (hit : F.BodilyEffectWitness h b x o)
    (transfer : F.BodilyEffectWitness h b x o → F.V.effort.tendsToPersist x → serves h b x o)
    (certifies : serves h b x o →
      F.V.evaluation.usefulTo h x ∧ F.V.evaluation.certainlyKnowsUseful h x) :
    serves h b x o ∧ F.V.evaluation.Good h x := by
  have work := transfer hit (F.V.core.III06 x finite)
  exact ⟨work,certifies work⟩

/-- An unindexed good evaluation can support an existential
operation witness only through a selection rule. It does not
yield a certificate for any arbitrary operation of the same body. -/
theorem IV31cGoodIffSomeCertifiedEpisode
    (conserves : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Operation → Prop)
    (h x : F.M.Thing)
    (select : F.V.evaluation.Good h x →
      ∃ b o, F.BodilyEffectWitness h b x o ∧ conserves h b x o)
    (certifies : ∀ b o, F.BodilyEffectWitness h b x o → conserves h b x o →
      F.V.evaluation.Good h x) :
    F.V.evaluation.Good h x ↔
      ∃ b o, F.BodilyEffectWitness h b x o ∧ conserves h b x o := by
  refine ⟨select,?_⟩
  rintro ⟨b,o,hit,benefit⟩
  exact certifies b o hit benefit


end EthicaClosed.ThroughIVAgency

#print axioms EthicaClosed.ThroughIVAgency.IV30DestructiveBodyEpisode
#print axioms EthicaClosed.ThroughIVAgency.IV31GoodFromWitnessedTransfer
#print axioms EthicaClosed.ThroughIVAgency.IV31cGoodIffSomeCertifiedEpisode
