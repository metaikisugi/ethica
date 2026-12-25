import Ethica.PartV.AssociationAndLove

namespace EthicaPartV
open EthicaPartII EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}
variable {A : EthicaPartIII.Vocabulary T.val.val} {C : ConatusVocabulary A}

theorem V18 (U : AgencyBridges T.val.val A) (X : ActiveAffectBridges D U C)
    (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (h g : S.val.val.Thing) (t : S.val.val.Time)
    (human : T.val.val.human h) (actual : S.val.val.Exists h)
    (locatesSameAdequateOrigin : ∀ e, E.attributesExternally h g e t →
      ∃ i, T.val.val.perceivesOccurrenceIdea h i ∧ T.val.val.AdequateIdea i ∧ U.causedThroughIdea h i e) :
    ¬ D.Hates h g t := by
  rintro ⟨e,sad,cause⟩
  obtain ⟨i,seen,adequate,orig⟩ := locatesSameAdequateOrigin e cause
  have active := ((EthicaPartIII.Extended.III01 S T A U H B P h human actual i seen).2 e orig).1 adequate
  cases EthicaPartIII.Extended.III59 S T A U C X h e t .sadness sad active with
  | inl eq => cases eq
  | inr eq => cases eq

theorem V18c (U : AgencyBridges T.val.val A) (X : ActiveAffectBridges D U C)
    (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (h g : S.val.val.Thing) (t q : S.val.val.Time)
    (human : T.val.val.human h) (actual : S.val.val.Exists h)
    (locatesSameAdequateOrigin : ∀ e, E.attributesExternally h g e q →
      ∃ i, T.val.val.perceivesOccurrenceIdea h i ∧ T.val.val.AdequateIdea i ∧ U.causedThroughIdea h i e) :
    D.Loves h g t → ¬ D.Hates h g q :=
  fun _ => V18 S T U X H B P h g q human actual locatesSameAdequateOrigin

theorem V19 (R : TruthBridges T.val.val) (F : DivineAffectScope D A)
    (g h : S.val.val.Thing) (t : S.val.val.Time) (hg : S.val.val.God g)
    (divineScope : ∀ i, F.belongsToDivineScope g i → R.referredToGodAsComplete i)
    (adequacyHere : ∀ i, R.referredToGodAsComplete i → S.val.val.isTrueIdea i → T.val.val.AdequateIdea i)
    (difference : ∀ e, F.alterationAsGod g e t → ∃ w v a,
      S.val.val.isCase w ∧ S.val.val.isCase v ∧ S.val.val.AttributeOf a g ∧
      S.val.val.attributeExpressedInCase w a g ∧ ¬ S.val.val.attributeExpressedInCase v a g)
    (triesForOrdinaryReciprocation : Prop)
    (rationalFeasibility : D.Loves h g t → triesForOrdinaryReciprocation → D.Loves g h t) :
    D.Loves h g t → ¬ triesForOrdinaryReciprocation :=
  fun loves tries => (V17c S T R F g h t hg divineScope adequacyHere difference).1
    (rationalFeasibility loves tries)
/-- V.19's three printed citations, up to opposing aims about a single
represented outcome. The impossibility of actual return is not itself
an image of losing the beloved. The relevant response and the practical
meaning of its removal are assumptions about that same outcome. -/
theorem V19OpposingAimsFromRepresentedLoss
    (R : TruthBridges T.val.val) (F : DivineAffectScope D A)
    (V : PreservationImages D) (K : ConductBridges V)
    (g h outcome lossResponse removalResponse remedy : S.val.val.Thing)
    (t : S.val.val.Time) (hg : S.val.val.God g)
    (divineScope : ∀ i, F.belongsToDivineScope g i → R.referredToGodAsComplete i)
    (adequacyHere : ∀ i, R.referredToGodAsComplete i → S.val.val.isTrueIdea i → T.val.val.AdequateIdea i)
    (difference : ∀ e, F.alterationAsGod g e t → ∃ w v a,
      S.val.val.isCase w ∧ S.val.val.isCase v ∧ S.val.val.AttributeOf a g ∧
      S.val.val.attributeExpressedInCase w a g ∧ ¬ S.val.val.attributeExpressedInCase v a g)
    (loves : D.Loves h g t) (attemptsOrdinaryReturn : Prop)
    (sameOutcome : attemptsOrdinaryReturn → K.intendsToBringAbout h outcome t)
    (attemptPicturesLossOfBeloved : ¬ D.Loves g h t → attemptsOrdinaryReturn →
      V.picturesDestroyed h g lossResponse t)
    (sameLossAscribedToOutcome : E.attributesExternally h outcome lossResponse t)
    (removalImage : V.picturesDestroyed h outcome removalResponse t)
    (removalAttributed : E.attributesExternally h remedy removalResponse t)
    (remedyRemovesOutcome : K.presentsRemovalAsOutcome h remedy outcome t) :
    ¬ D.Loves g h t ∧ (attemptsOrdinaryReturn →
      K.intendsToBringAbout h outcome t ∧ D.Harm h lossResponse t ∧ K.intendsToRemove h outcome t) ∧
    ((K.intendsToBringAbout h outcome t → ¬ K.intendsToRemove h outcome t) → ¬ attemptsOrdinaryReturn) := by
  have noReturn := (V17c S T R F g h t hg divineScope adequacyHere difference).1
  have opposed (tries : attemptsOrdinaryReturn) :
      K.intendsToBringAbout h outcome t ∧ D.Harm h lossResponse t ∧ K.intendsToRemove h outcome t := by
    have harm := (V.III19 h g lossResponse t loves).1 (attemptPicturesLossOfBeloved noReturn tries)
    have dislikes : D.Hates h outcome t := ⟨lossResponse,harm,sameLossAscribedToOutcome⟩
    exact ⟨sameOutcome tries,harm,K.III28Remove h outcome removalResponse remedy t
      dislikes removalImage removalAttributed remedyRemovesOutcome⟩

  exact ⟨noReturn,opposed,fun coherent tries => coherent (opposed tries).1 (opposed tries).2.2⟩

/-- III.5 supplies the local exclusion only if the two intentions
are linked to two operative effects in the same bearer and the
removing effect destroys the producing one. Opposed aims alone
need not meet either condition. -/
theorem V19LocalCoherenceThroughIII05 {V : PreservationImages D}
    (K : ConductBridges V) (C : ConatusVocabulary A) (B : C.ConatusBridges)
    (h outcome producing removing : S.val.val.Thing) (t : S.val.val.Time)
    (operateInSameBearer : K.intendsToBringAbout h outcome t →
      K.intendsToRemove h outcome t → C.cooccursInBearer removing producing h)
    (destroysProducingEffect : C.destroys removing producing) :
    K.intendsToBringAbout h outcome t → ¬ K.intendsToRemove h outcome t := by
  intro makes undoes
  exact EthicaPartIII.Extended.III05 S T C B removing producing destroysProducingEffect
    ⟨h,operateInSameBearer makes undoes⟩

#print axioms EthicaPartV.Extended.V19LocalCoherenceThroughIII05


end Extended

theorem V20 (F : Recurrence M) (h old new : M.Thing) (newOccasion : M.Time)
    (distinct : newOccasion ∉ F.revivals h old)
    (adds : F.revivals h new = newOccasion :: F.revivals h old)
    (nonrival envies jealous : Prop) (shared : nonrival)
    (envyRequiresRivalHolding : envies → ¬ nonrival)
    (jealousRequiresRivalHolding : jealous → ¬ nonrival)
    (support : List Nat) (contributes : Nat) (positive : 0 < contributes) :
    ¬ envies ∧ ¬ jealous ∧ combinedForce support < combinedForce (contributes :: support) :=
  ⟨fun e => envyRequiresRivalHolding e shared,fun j => jealousRequiresRivalHolding j shared,
    (V11 F h old new newOccasion distinct adds support contributes positive).2.1⟩

structure TemporalMind (N : EthicaPartII.Vocabulary M) where
  bodyEnduresAt : M.Thing → M.Time → Prop
  imaginesAt : M.Thing → M.Thing → M.Time → Prop
  recallsAt : M.Thing → M.Thing → M.Time → Prop
  marksActualBodilyAffectionAt : M.Thing → M.Thing → M.Time → Prop
  b21ImaginationRequiresActualAffection : ∀ h x b t, N.directMindObject h b →
    imaginesAt h x t → marksActualBodilyAffectionAt h b t
  b21RecallRequiresActualAffection : ∀ h x b t, N.directMindObject h b →
    recallsAt h x t → marksActualBodilyAffectionAt h b t
  b21ActualBodilyAffectionRequiresSameDuration : ∀ h b t,
    marksActualBodilyAffectionAt h b t → bodyEnduresAt b t

theorem V21 (W : TemporalMind N) (h b x : M.Thing) (t : M.Time)
    (direct : N.directMindObject h b) :
    (W.imaginesAt h x t → W.bodyEnduresAt b t) ∧
    (W.recallsAt h x t → W.bodyEnduresAt b t) :=
  ⟨fun images => W.b21ActualBodilyAffectionRequiresSameDuration h b t
      (W.b21ImaginationRequiresActualAffection h x b t direct images),
    fun recalls => W.b21ActualBodilyAffectionRequiresSameDuration h b t
      (W.b21RecallRequiresActualAffection h x b t direct recalls)⟩

structure EternalAspect (N : EthicaPartII.Vocabulary M) where
  necessityAspectOf : M.Idea → M.Thing → Prop
  eternallyConceived : M.Idea → Prop
  contributesToMindEssence : M.Idea → M.Thing → Prop
  mentallyLastsAt : M.Thing → M.Time → Prop
  personalMemoryAt : M.Thing → M.Time → Prop
  b22ProjectBodilyEssenceFromWhole :
    ∀ g b whole, M.God g → N.comprehensiveIdeaOf whole g →
      M.ExistsNecessarily (N.ideaMode whole) → M.InGod g (N.ideaMode whole) →
      M.causes g (.essence b) → M.dependsForKnowledge (.essence b) g →
      ∃ i, M.ideatum i = .essence b ∧ M.InGod g (N.ideaMode i) ∧ necessityAspectOf i b ∧
        eternallyConceived i
  b23SameDirectBodySuppliesEssentialAspect :
    ∀ h b i, N.directMindObject h b → M.ideatum i = .essence b →
      necessityAspectOf i b → contributesToMindEssence i h

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)

theorem V21WithDuration (W : TemporalMind T.val.val) (B : ContainmentBridges T.val.val)
    (g h b x : S.val.val.Thing) (root i : S.val.val.Idea) (t : S.val.val.Time)
    (hg : S.val.val.God g) (comp : T.val.val.comprehensiveIdeaOf root g)
    (rootRep : S.val.val.ideatum root = .existence g) (essenceRep : S.val.val.ideatum i = .essence b)
    (contained : ∃ a, S.val.val.AttributeOf a g ∧ T.val.val.formalEssenceInAttribute b a)
    (direct : T.val.val.directMindObject h b)
    (interval : W.bodyEnduresAt b t → S.val.val.Exists b ∧ ∃ l r, T.val.val.Duration b l r) :
    W.recallsAt h x t → W.bodyEnduresAt b t ∧ T.val.val.ideaRepresentsTemporalExistence i b := by
  intro recall
  have bodyAlive := (V21 W h b x t direct).2 recall
  obtain ⟨actual,duration⟩ := interval bodyAlive
  exact ⟨bodyAlive,(EthicaPartII.Extended.II08cConditional S T B g b root i hg comp rootRep essenceRep contained).2
    actual duration⟩

theorem V22 (R : EternalAspect T.val.val) (b : S.val.val.Thing)
    (actual : S.val.val.Exists b) (nongod : ∀ g, S.val.val.God g → b ≠ g) :
    ∃ g i, S.val.val.God g ∧ S.val.val.ideatum i = .essence b ∧ S.val.val.InGod g (T.val.val.ideaMode i) ∧
      R.necessityAspectOf i b ∧ R.eternallyConceived i := by
  obtain ⟨g,hg,productive⟩ := EthicaPartI.Extended.I25 S
  have causes := (productive b actual (nongod g hg)).2
  have depends := (EthicaPartI.Core.A4 S.val g (.essence b) causes).1
  obtain ⟨root,whole,necessary,inGod⟩ := EthicaPartII.Extended.II03 S T g hg
  obtain ⟨i,id,contained,aspect,eternal⟩ :=
    R.b22ProjectBodilyEssenceFromWhole g b root hg whole necessary inGod causes depends
  exact ⟨g,i,hg,id,contained,aspect,eternal⟩

theorem V23 (R : EternalAspect T.val.val)
    (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
    (h g : S.val.val.Thing) (human : T.val.val.human h)
    (actual : S.val.val.Exists h) (hg : S.val.val.God g)
    (proper : ∀ b, T.val.val.Body b → ∀ deity, S.val.val.God deity → b ≠ deity) :
    ∃ b i, T.val.val.directMindObject h b ∧ S.val.val.ideatum i = .essence b ∧
      R.necessityAspectOf i b ∧ R.eternallyConceived i ∧ R.contributesToMindEssence i h := by
  obtain ⟨b,_,_,body,finite,_,_,_,direct,_⟩ :=
    EthicaPartII.Extended.II13 S T H B P F O D h g human actual hg
  obtain ⟨_,i,_,rep,_,aspect,eternal⟩ := V22 S T R b finite.1 (proper b body)
  exact ⟨b,i,direct,rep,aspect,eternal,R.b23SameDirectBodySuppliesEssentialAspect h b i direct rep aspect⟩
end Extended

theorem eternalAspectDoesNotEntailAutobiographicalRecall :
    ∃ eternal : Bool → Prop, ∃ recalls : Bool → Nat → Prop,
      eternal true ∧ ¬ ∃ t, recalls true t :=
  ⟨fun b => b = true,fun _ _ => False,rfl,fun ⟨_,impossible⟩ => impossible⟩

namespace EternalAspect
/-- Exactly those pairs forced by B23 with the other vocabulary fixed. -/
def V23DirectContribution {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
    (E : EternalAspect N) (i : M.Idea) (h : M.Thing) : Prop :=
  ∃ b, N.directMindObject h b ∧ M.ideatum i = .essence b ∧ E.necessityAspectOf i b

theorem V23DirectContributionForcesRegistered {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
    (E : EternalAspect N) (i : M.Idea) (h : M.Thing)
    (direct : E.V23DirectContribution i h) : E.contributesToMindEssence i h := by
  obtain ⟨b,own,tag,aspect⟩ := direct
  exact E.b23SameDirectBodySuppliesEssentialAspect h b i own tag aspect

/-- B23 remains valid after restricting contribution to its direct inputs. -/
def V23DirectOnly {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
    (E : EternalAspect N) : EternalAspect N :=
  { E with
    contributesToMindEssence := E.V23DirectContribution
    b23SameDirectBodySuppliesEssentialAspect := fun _ b _ own tag aspect =>
      ⟨b,own,tag,aspect⟩ }

/-- B23 also allows a single extra pair, without modifying the causal,
representational, durational, or memory vocabulary. -/
def V23AllowOnePair {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
    (E : EternalAspect N) (j : M.Idea) (k : M.Thing) : EternalAspect N :=
  { E with
    contributesToMindEssence := fun i h => E.contributesToMindEssence i h ∨ (i = j ∧ h = k)
    b23SameDirectBodySuppliesEssentialAspect := fun h b i own tag aspect =>
      Or.inl (E.b23SameDirectBodySuppliesEssentialAspect h b i own tag aspect) }

theorem V23AllowOnePairAgreesElsewhere {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
    (E : EternalAspect N) (i j : M.Idea) (h k : M.Thing) (elsewhere : ¬ (i = j ∧ h = k)) :
    (E.V23AllowOnePair j k).contributesToMindEssence i h ↔ E.contributesToMindEssence i h :=
  ⟨fun extra => extra.elim id (fun added => (elsewhere added).elim),Or.inl⟩

end EternalAspect

end EthicaPartV
#print axioms EthicaPartV.Extended.V18
#print axioms EthicaPartV.Extended.V18c
#print axioms EthicaPartV.Extended.V19
#print axioms EthicaPartV.V20
#print axioms EthicaPartV.V21
#print axioms EthicaPartV.Extended.V22
#print axioms EthicaPartV.Extended.V23
#print axioms EthicaPartV.Extended.V21WithDuration

#print axioms EthicaPartV.Extended.V19OpposingAimsFromRepresentedLoss

#print axioms EthicaPartV.EternalAspect.V23DirectContributionForcesRegistered
#print axioms EthicaPartV.EternalAspect.V23AllowOnePairAgreesElsewhere
