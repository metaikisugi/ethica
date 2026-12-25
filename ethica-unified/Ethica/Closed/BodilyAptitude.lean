import Ethica.Closed.SharedGoodConcern

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency)

structure BodilyAptitudeVocabulary where
  inputAt : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  outputAt : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  changesFromTo : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Thing → Prop

def Broadens (A : BodilyAptitudeVocabulary F) (b low high : F.M.Thing) : Prop :=
  (∀ o, A.inputAt b low o → A.inputAt b high o) ∧
  (∀ o, A.outputAt b low o → A.outputAt b high o) ∧
  ∃ o, (A.inputAt b high o ∧ ¬ A.inputAt b low o) ∨
    (A.outputAt b high o ∧ ¬ A.outputAt b low o)

/-- The image of the input roster in perceived ideas may have
collisions; extra operations are not automatically extra ideas. -/
def InputIdeaInRoster (A : BodilyAptitudeVocabulary F)
    (h b level : F.M.Thing) (i : F.M.Idea) : Prop :=
  ∃ o, A.inputAt b level o ∧ F.N.occurrenceRepresentedBy i b o ∧
    F.N.perceivesOccurrenceIdea h i

theorem IV38InputIdeaRosterInclusion (A : BodilyAptitudeVocabulary F)
    (h b low high : F.M.Thing) (gain : Broadens F A b low high) :
    ∀ i, F.InputIdeaInRoster A h b low i → F.InputIdeaInRoster A h b high i := by
  rintro i ⟨o,eligible,rep,seen⟩
  exact ⟨o,gain.1 o eligible,rep,seen⟩

structure BodilyAptitudeLaws (A : BodilyAptitudeVocabulary F)
    (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
    {W : BodyMotion F.N} (Q : HumanBodyVocabulary W) where
  eligibleInputUsesSameBody :
    ∀ b s o, A.inputAt b s o → AffectedInput Q b o
  eligibleOutputUsesSameBody :
    ∀ b s o, A.outputAt b s o → AffectingOutput Q b o
  realGainInPerceptibleUseIsRationallyUseful :
    ∀ h b x low high o, F.N.directMindObject h b → A.changesFromTo b x low high →
      Broadens F A b low high → PerceivesBodilyOperation (N := F.N) h b o →
      ((A.inputAt b high o ∧ ¬ A.inputAt b low o) ∨
        (A.outputAt b high o ∧ ¬ A.outputAt b low o)) → U.rationallyJudgesUseful h x
  rationalRecognitionOfThisGainCountsAsGood :
    ∀ h b x low high, F.N.directMindObject h b → A.changesFromTo b x low high →
      Broadens F A b low high → U.rationallyJudgesUseful h x → U.contributesToUnderstanding h x →
      F.V.evaluation.Good h x
  realLossOfPerceptibleUseIsBad :
    ∀ h b x low high o, F.N.directMindObject h b → A.changesFromTo b x high low →
      Broadens F A b low high → PerceivesBodilyOperation (N := F.N) h b o →
      ((A.inputAt b high o ∧ ¬ A.inputAt b low o) ∨
        (A.outputAt b high o ∧ ¬ A.outputAt b low o)) → F.V.evaluation.Bad h x

theorem IV38PerceptibleChange (S : F.asAgency.ConstitutionalContext)
    (A : BodilyAptitudeVocabulary F)
    (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
    (W : BodyMotion F.N) (Q : HumanBodyVocabulary W) (L : SixBodyPostulates Q)
    (K : PerceptionBridges Q) (J : BodilyAptitudeLaws F A U Q)
    (h g x low high : F.M.Thing) (hh : F.N.human h)
    (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (range : ∀ b, F.N.directMindObject h b → Broadens F A b low high) :
    ∃ b o, F.N.directMindObject h b ∧ PerceivesBodilyOperation (N := F.N) h b o ∧
      (A.changesFromTo b x low high → U.rationallyJudgesUseful h x ∧ U.contributesToUnderstanding h x) ∧
      (A.changesFromTo b x high low → F.V.evaluation.Bad h x) := by
  let I := F.V.core.toThroughII.I
  let T := F.V.core.toThroughII.II
  obtain ⟨b,_,own,covered,_,_⟩ :=
    Extended.II14 I T F.individuals F.constitution F.mentalPart S.finite S.occurrence S.body
      W Q L K h g hh fh.1 hg
  have gains := range b own
  obtain ⟨o,extra⟩ := gains.2.2
  have seen := covered o (extra.elim
    (fun z => .inl (J.eligibleInputUsesSameBody b high o z.1))
    (fun z => .inr (J.eligibleOutputUsesSameBody b high o z.1)))
  refine ⟨b,o,own,seen,?_,fun change => J.realLossOfPerceptibleUseIsBad h b x low high o own change gains seen extra⟩
  intro change
  have useful := J.realGainInPerceptibleUseIsRationallyUseful h b x low high o own change gains seen extra
  exact ⟨useful,F.V.IV26 U h x fh useful⟩

theorem IV38 (S : F.asAgency.ConstitutionalContext)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (Y : KnowledgeRoutes F.N) (B : KnowledgeKindBridges F.N Y R E)
    (C : ThroughIIConstitution.ReflectedCertaintyLaws (F.asAgency.atConstitution S) R)
    (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
    (V : CertainUtilityLaws F S R Y C U) (A : BodilyAptitudeVocabulary F)
    (W : BodyMotion F.N) (Q : HumanBodyVocabulary W) (L : SixBodyPostulates Q)
    (K : PerceptionBridges Q) (J : BodilyAptitudeLaws F A U Q)
    (h g x low high : F.M.Thing) (hh : F.N.human h)
    (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (range : ∀ b, F.N.directMindObject h b → Broadens F A b low high) :
    ∃ b o, F.N.directMindObject h b ∧ PerceivesBodilyOperation (N := F.N) h b o ∧
      (A.changesFromTo b x low high → F.V.evaluation.Good h x ∧ U.contributesToUnderstanding h x) ∧
      (A.changesFromTo b x high low → F.V.evaluation.Bad h x ∧ U.impedesUnderstanding h x) := by
  obtain ⟨b,o,own,seen,up,down⟩ := F.IV38PerceptibleChange S A U W Q L K J h g x low high hh fh hg range
  refine ⟨b,o,own,seen,?_,?_⟩
  · intro change
    obtain ⟨useful,understanding⟩ := up change
    exact ⟨J.rationalRecognitionOfThisGainCountsAsGood h b x low high own change
      (range b own) useful understanding,understanding⟩
  · intro change
    have bad := down change
    exact ⟨bad,(F.IV27 S R E X Y B C U V h g x hh fh hg).2 bad⟩

end EthicaClosed.ThroughIVAgency
