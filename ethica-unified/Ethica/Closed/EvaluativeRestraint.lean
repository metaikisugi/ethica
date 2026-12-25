import Ethica.Closed.ConsciousEvaluation

namespace EthicaClosed
open EthicaPartII

structure EvaluativeRestraintLaws (F : ThroughIIIAgency)
    (K : F.ConstitutionalContext) (A : (F.atConstitution K).AffectionLayer)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) (B : PassionStrengthLaws F K A V P L)
    (D : CounterPassionLaws F K A V P L B) (Q : ConsciousEvaluationLaws F V)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (N : PositiveContentLaws F R E) where
  mentionedInPositiveScope : F.M.Case → F.M.Thing → F.M.Thing → F.M.Idea → F.M.Thing → Prop
  checkByTruthAlone : F.M.Case → F.M.Thing → F.M.Thing → F.M.Idea → Prop
  checkByEvaluation : F.M.Case → F.M.Thing → F.M.Thing → F.M.Idea → Prop
  carriesThisEvaluation : F.M.Case → F.M.Thing → F.M.Thing → F.M.Idea → F.M.Idea → F.M.Thing → Prop
  truthAttenuationWouldEraseContent :
    ∀ w h e i q k, mentionedInPositiveScope w h e i q → F.M.isTrueIdea k →
      checkByTruthAlone w h e k → N.erasedByTruthAsSuch h i q
  evaluationIntervenesInSameEpisode :
    ∀ w h e k, checkByEvaluation w h e k → D.checked w h e ∨ D.removed w h e
  exactInterventionMatchesEvaluation :
    ∀ w h e b value y o i k j z,
      checkByEvaluation w h e k → Q.concerns h value b o →
      F.N.occurrenceRepresentedBy i b o → F.M.ideatum k = .existence (F.N.ideaMode i) →
      Q.consciouslyUptakes h i k → D.counterBodilyState w h b o y →
      F.N.occurrenceRepresentedBy j b o → D.fromBodilyIdea w h j z →
      carriesThisEvaluation w h value i k z

namespace ThroughIIIAgency
variable (F : ThroughIIIAgency) (K : F.ConstitutionalContext)
    (A : (F.atConstitution K).AffectionLayer)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) (B : PassionStrengthLaws F K A V P L)
    (D : CounterPassionLaws F K A V P L B) (Q : ConsciousEvaluationLaws F V)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (N : PositiveContentLaws F R E)
    (J : EvaluativeRestraintLaws F K A V P L B D Q R E N)

theorem IV14TruthAspect (w : F.M.Case) (h e q : F.M.Thing) (i k : F.M.Idea)
    (content : N.positiveIn q i) (trueAspect : F.M.isTrueIdea i) (truth : F.M.isTrueIdea k)
    (aboutTarget : J.mentionedInPositiveScope w h e i q) :
    ¬ J.checkByTruthAlone w h e k := by
  intro checks
  exact F.IV01PositiveInTrueScope R E N h i q content trueAspect
    (J.truthAttenuationWouldEraseContent w h e i q k aboutTarget truth checks)

theorem IV14AffectAspect (S : (F.atConstitution K).ReflectionLayer)
    (T : MetaperceptionBridges (F.atConstitution K).N S.links)
    (w : F.M.Case) (h e value g : F.M.Thing) (k : F.M.Idea)
    (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (god : F.M.God g)
    (atCase : B.inCase w h e) (passive : F.layer.affect.Suffers h e)
    (knownGoodOrBad : V.Good h value ∨ V.Bad h value) (truth : F.M.isTrueIdea k)
    (checks : J.checkByEvaluation w h e k)
    (sameAssessment : ∀ b y o, D.counterBodilyState w h b o y →
      F.N.objectOccurrence b o ∧ Q.concerns h value b o)
    (sameReflection : ∀ b y o i l, D.counterBodilyState w h b o y →
      F.N.occurrenceRepresentedBy i b o → F.M.ideatum l = .existence (F.N.ideaMode i) → l = k) :
    ∃ b y o i z, D.counterBodilyState w h b o y ∧
      F.N.occurrenceRepresentedBy i b o ∧ F.M.isTrueIdea k ∧ Q.consciouslyUptakes h i k ∧ (Q.joyAs h b o i ∨ Q.sadnessAs h b o i) ∧
      J.carriesThisEvaluation w h value i k z ∧ D.affectOpposite w h z e ∧ D.affectStronger w h z e := by
  have change := J.evaluationIntervenesInSameEpisode w h e k checks
  obtain ⟨b,_,y,o,j,z,direct,_,counter,repJ,_,_,_,fromJ,opposed,stronger⟩ :=
    F.IV07 K A V P L B D w h e g human finite god atCase passive change
  obtain ⟨occ,relevant⟩ := sameAssessment b y o counter
  obtain ⟨i,l,rep,tag,good,bad⟩ := F.IV08 K V Q S T h g b value o human finite god direct occ relevant
  have lk := sameReflection b y o i l counter rep tag
  subst l
  have consciousValence : Q.consciouslyUptakes h i k ∧ (Q.joyAs h b o i ∨ Q.sadnessAs h b o i) := by
    rcases knownGoodOrBad with affirmative | negative
    · obtain ⟨joy,aware,_⟩ := good.mp affirmative
      exact ⟨aware,.inl joy⟩
    · obtain ⟨sad,aware,_⟩ := bad.mp negative
      exact ⟨aware,.inr sad⟩
  exact ⟨b,y,o,i,z,counter,rep,truth,consciousValence.1,consciousValence.2,
    J.exactInterventionMatchesEvaluation w h e b value y o i k j z checks relevant rep tag
      consciousValence.1 counter repJ fromJ,opposed,stronger⟩

end ThroughIIIAgency
end EthicaClosed
