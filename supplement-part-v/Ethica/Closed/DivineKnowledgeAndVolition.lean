import Ethica.Closed.RationalCertainty
import Ethica.PartII.II46ToII49

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : EthicaClosed.ThroughIIConstitution)

/-- The eternal divine aspect is the common feature, not the
complete explanatory history of the external individual. -/
theorem II46 (W : BodyMotion F.N) (L : InteractionLaws W)
    (C : AffectionContent W) (Q : EssenceInvolvementBridges F.N)
    (S : CommonalityVocabulary F.N) (K : CommonNotionBridges F.N S C)
    (D : DivineKnowledgeBridges F.N Q S C K) (g x h b e : F.M.Thing)
    (o : F.M.Operation) (j i : F.M.Idea) (hg : F.M.God g)
    (finite : F.M.FiniteDeterminate x) (rj : F.M.ideatum j = .existence x)
    (body : F.N.Body b) (external : F.N.Body e)
    (joint : W.jointlyDeterminesEffect b e o)
    (rep : F.N.occurrenceRepresentedBy i b o) (seen : F.N.perceivesOccurrenceIdea h i) :
    Q.involvesEternalInfiniteDivineEssence j g ∧
      ∃ k, K.isIdeaOfFeature k (D.divineEssenceFeature g) ∧ F.N.perceivesOccurrenceIdea h k ∧
        F.N.AdequateIdea k := by
  obtain ⟨_,_,_,_,_,divine⟩ := F.II45 Q g x j hg finite rj
  exact ⟨divine,F.commonFeatureAtPercept W L C S K F.N.Body (D.divineEssenceFeature g) h b e o i
    (D.b46EssenceIsCommonAtBothScales g j divine) body external joint
    (D.b46AffectionPreservesDivineAspect g b e o hg body external joint) rep seen⟩

/-- Construct the divine feature available to this human from the
constitutive body and one actual bodily affection. All references
are to the designated God from the start. -/
theorem II47 (W : BodyMotion F.N) (L : InteractionLaws W)
    (C : AffectionContent W) (Q : EssenceInvolvementBridges F.N)
    (S : CommonalityVocabulary F.N) (K : CommonNotionBridges F.N S C)
    (D : DivineKnowledgeBridges F.N Q S C K) (h g : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∃ b j e o i k, F.N.directMindObject h b ∧ F.N.primaryIdeaFor j h ∧
      W.jointlyDeterminesEffect b e o ∧ F.N.occurrenceRepresentedBy i b o ∧ F.N.perceivesOccurrenceIdea h i ∧
      Q.involvesEternalInfiniteDivineEssence j g ∧ K.isIdeaOfFeature k (D.divineEssenceFeature g) ∧
      F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k := by
  obtain ⟨b,j,body,finite,primary,tag,own,_,perception⟩ := F.II13 h g human actual hg
  obtain ⟨e,o,external,joint,occ⟩ := D.b47AccessibleConcreteAffection h b g human own body hg
  obtain ⟨i,rep,_,_,seen⟩ := perception o occ
  obtain ⟨divine,k,feature,seenK,adequate⟩ :=
    F.II46 W L C Q S K D g b h b e o j i hg finite tag body external joint rep seen
  exact ⟨b,j,e,o,i,k,own,primary,joint,rep,seen,divine,feature,seenK,adequate⟩

/-- A determinate willing is carried by a determinate idea-mode,
and its proximate and iterated causes are not its ideatum. -/
theorem II48ForDeterminateWilling
    (independent : F.M.Thing → F.M.Operation → Prop) (h g : F.M.Thing) (o : F.M.Operation)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (operative : ∀ i, F.N.primaryIdeaFor i h →
      F.M.DeterminateIn F.M.actualCase (F.N.ideaMode i) o)
    (noDeterminer : ∀ i p, F.N.primaryIdeaFor i h → independent h o →
      p ≠ F.N.ideaMode i → ¬ F.M.determinesThis p (F.N.ideaMode i) o) :
    ¬ independent h o ∧
      ∃ b z, F.N.directMindObject h b ∧ F.N.primaryIdeaFor z.val.1 h ∧ z.val.2 = o ∧
      F.M.ideatum z.val.1 = .existence b ∧
      (∃ a, F.M.thoughtAttribute a ∧
        F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode z.val.1)) ∧
      ∃ seq : Nat → OperativeIdeaState F.N F.M.actualCase,
        seq 0 = z ∧ ∀ n, FormalIdeaPredecessor F.N F.M.actualCase (seq (n+1)) (seq n) := by
  obtain ⟨b,i,_,finite,primary,tag,own,_,_⟩ := F.II13 h g human actual hg
  let z : OperativeIdeaState F.N F.M.actualCase :=
    ⟨(i,o),⟨b,tag,finite⟩,operative i primary⟩
  have ac := F.toThroughII.I.property.b13ActualCaseAdmissible
  obtain ⟨seq,start,relation⟩ :=
    (F.toThroughII.II09WithFormalRole F.finiteIdeas g hg _ ac z).2
  have first := relation 0
  rw [start] at first
  have role := (F.toThroughII.II09WithFormalRole F.finiteIdeas g hg _ ac z).1
  exact ⟨fun assumedIndependent =>
    noDeterminer i _ primary assumedIndependent first.1 first.2.2,
    b,z,own,primary,rfl,tag,role,seq,start,relation⟩

/-- A determinate willing is carried by a determinate idea-mode,
and its proximate and iterated causes are not its ideatum. -/
theorem II48 (V : VolitionBridges F.N) (h g : F.M.Thing) (o : F.M.Operation)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (willing : V.willsOperation h o) :
    ¬ V.independentVolitionalSource h o ∧
      ∃ b z, F.N.directMindObject h b ∧ F.N.primaryIdeaFor z.val.1 h ∧ z.val.2 = o ∧
      F.M.ideatum z.val.1 = .existence b ∧
      (∃ a, F.M.thoughtAttribute a ∧
        F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode z.val.1)) ∧
      ∃ seq : Nat → OperativeIdeaState F.N F.M.actualCase,
        seq 0 = z ∧ ∀ n, FormalIdeaPredecessor F.N F.M.actualCase (seq (n+1)) (seq n) :=
  F.II48ForDeterminateWilling V.independentVolitionalSource h g o human actual hg
    (fun i primary => V.b48OperationIsDeterminate h i o primary willing)
    (fun i p primary => V.b48IndependentSourceHasNoExternalDeterminer h i o p primary)

/-- The D2 stage needs selection of a particular concept, but does
    not require the numerical-identity clause. -/
theorem II49DependenceWithoutNumericalIdentity (h v : F.M.Thing)
    (select : ∃ i, F.N.IdeaOfMind i h ∧ F.N.EssentialBySetting v (F.N.ideaMode i)) :
    ∃ i, F.N.IdeaOfMind i h ∧ F.N.EssentialByDoubleDependence v (F.N.ideaMode i) := by
  obtain ⟨i,concept,setting⟩ := select
  exact ⟨i,concept,(F.toThroughII.II.val.property.d2 v (F.N.ideaMode i)).mp setting⟩

/-- I.4 provides an alternative only if its own distinction tests
    agree. D2 does not establish that stronger agreement. -/
theorem II49IdentityIfI04ProfilesAgree (v : F.M.Thing) (i : F.M.Idea)
    (actualV : F.M.Exists v) (actualI : F.M.Exists (F.N.ideaMode i))
    (attributeAgreement : ∀ a, F.M.AttributeProfile v a ↔ F.M.AttributeProfile (F.N.ideaMode i) a)
    (affectionAgreement : ∀ r m s, F.M.AffectionProfile v r m s ↔
      F.M.AffectionProfile (F.N.ideaMode i) r m s) :
    v = F.N.ideaMode i :=
  EthicaPartI.Audit.i04ImpliesProfileSeparation F.M
    (EthicaPartI.Extended.I04 F.toThroughII.I) v (F.N.ideaMode i)
    actualV actualI attributeAgreement affectionAgreement

/-- D2 gives conceptual and existential inseparability; it does
not by itself make the act and idea numerically equal. -/
theorem II49 (V : VolitionBridges F.N) (h v : F.M.Thing)
    (human : F.N.human h) (affirmation : V.affirmationMode h v) :
    ∃ i, F.N.IdeaOfMind i h ∧ F.N.EssentialByDoubleDependence v (F.N.ideaMode i) ∧ v = F.N.ideaMode i := by
  obtain ⟨i,concept,dependentBothWays⟩ := F.II49DependenceWithoutNumericalIdentity h v
    (V.b49JudgmentCoupledToOneConcept h v human affirmation)
  exact ⟨i,concept,dependentBothWays,V.b49ConstitutiveActNotAnExtraMode h v i affirmation concept dependentBothWays⟩

theorem II49c (V : VolitionBridges F.N) (h : F.M.Thing) (human : F.N.human h) :
    ∀ v, V.affirmationMode h v ↔ ∃ i, F.N.IdeaOfMind i h ∧ v = F.N.ideaMode i := by
  intro v
  constructor
  · intro affirmation
    obtain ⟨i,concept,_,same⟩ := F.II49 V h v human affirmation
    exact ⟨i,concept,same⟩
  · rintro ⟨i,concept,rfl⟩
    exact V.b49ConceptHasConstitutiveJudgment h i concept

/-- Distinguish the action coordinate o from the assertive
mode v. This is the judgmental sense of willing, not appetite. -/
structure JudgmentalWilling (V : VolitionBridges F.N) : Prop where
  particularJudgmentMode :
    ∀ h o, V.willsOperation h o → ∃ v, V.affirmationMode h v

/-- The same willing is not an independent source. For its
assertive mode the concept is given by II.49, not by the causal
predecessor in II.48. -/
theorem II49ForActualWilling (V : VolitionBridges F.N) (J : JudgmentalWilling F V)
    (h g : F.M.Thing) (o : F.M.Operation) (human : F.N.human h) (actual : F.M.Exists h)
    (hg : F.M.God g) (willing : V.willsOperation h o) :
    ¬ V.independentVolitionalSource h o ∧
      ∃ v i, V.affirmationMode h v ∧ F.N.IdeaOfMind i h ∧ v = F.N.ideaMode i := by
  have noSource := (F.II48 V h g o human actual hg willing).1
  obtain ⟨v,assertive⟩ := J.particularJudgmentMode h o willing
  obtain ⟨i,concept,_,same⟩ := F.II49 V h v human assertive
  exact ⟨noSource,v,i,assertive,concept,same⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.II46
#print axioms EthicaClosed.ThroughIIConstitution.II47
#print axioms EthicaClosed.ThroughIIConstitution.II48
#print axioms EthicaClosed.ThroughIIConstitution.II49
#print axioms EthicaClosed.ThroughIIConstitution.II49c
#print axioms EthicaClosed.ThroughIIConstitution.II49ForActualWilling
