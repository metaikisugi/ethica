import Ethica.Closed.WholeBodyValence

namespace EthicaClosed.ThroughIVAgency
open EthicaPartII EthicaPartIII
variable (F : ThroughIVAgency) (S : F.asAgency.ConstitutionalContext)
  (A : BodilyAptitudeVocabulary F)
  (U : EthicaPartIV.Understanding F.V.evaluation F.V.effort F.V.practical)
  (P : QualitativeExternalPower F.asAgency F.V.evaluation)
  (L : DependenceAtEffect F.asAgency)
  (H : (F.asAgency.atConstitution S).AffectionLayer)
  (B : PassionStrengthLaws F.asAgency S H F.V.evaluation P L)
  (C : CounterPassionLaws F.asAgency S H F.V.evaluation P L B)

structure LocalPleasureLaws where
  localizedPleasure : F.M.Case → F.M.Thing → F.M.Thing → Prop
  painInThisCase : F.M.Case → F.M.Thing → F.M.Thing → Prop
  recoveredCapacity : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  indirectlyUseful : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  persistingLocalPleasureDisplacesOperations :
    ∀ w h b e lo hi, F.N.directMindObject h b → localizedPleasure w h e →
      B.outweighsOwnPower w h e → B.stubbornlyAdheres w h e →
      A.changesFromTo b e hi lo ∧ Broadens F A b lo hi
  sameSuppressionByPainCanRetainCapacity :
    ∀ w h b e z, F.N.directMindObject h b → localizedPleasure w h e → painInThisCase w h z →
      C.affectOpposite w h z e → C.affectStronger w h z e → (C.checked w h e ∨ C.removed w h e) →
      recoveredCapacity w h z e
  retainedCapacityMakesThisPainIndirectlyUseful :
    ∀ w h z e, recoveredCapacity w h z e → indirectlyUseful w h z e

theorem IV43Excess (D : LocalPleasureLaws F S A P L H B C)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (Y : KnowledgeRoutes F.N) (N₀ : KnowledgeKindBridges F.N Y R E)
    (T : ThroughIIConstitution.ReflectedCertaintyLaws (F.asAgency.atConstitution S) R)
    (V : CertainUtilityLaws F S R Y T U)
    (BM : BodyMotion F.N) (HB : HumanBodyVocabulary BM) (BP : SixBodyPostulates HB)
    (K : PerceptionBridges HB) (J : BodilyAptitudeLaws F A U HB)
    (w : F.M.Case) (h e g b c lo hi : F.M.Thing) (o : F.M.Operation)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (ownUnique : ∀ d, F.N.directMindObject h d → d = b)
    (pleasure : D.localizedPleasure w h e) (entry : B.inCase w h e)
    (passive : F.V.core.affect.Suffers h e)
    (contrib : B.contributesToEpisode w h e c) (outside : c ≠ b)
    (body : B.bodilyEpisode w h e b c o) (strong : P.stronger h c) :
    B.stubbornlyAdheres w h e ∧ F.V.evaluation.Bad h e := by
  have power := F.asAgency.IV05FromCause S H F.V.evaluation P L B w h e g b c o
    hh fh hg entry passive contrib outside body
  have over := B.strongerCauseTransfersToPassion w h e c contrib power.2.1 strong
  have holds := B.greatPersistenceCanHoldPassion w h e c contrib power.2.2.2 over
  obtain ⟨change,wide⟩ := D.persistingLocalPleasureDisplacesOperations w h b e lo hi own pleasure over holds
  have range d hd := (ownUnique d hd).symm ▸ wide
  obtain ⟨d,_,hd,_,_,down⟩ := F.IV38 S R E X Y N₀ T U V A BM HB BP K J h g e lo hi hh fh hg range
  exact ⟨holds,(down ((ownUnique d hd).symm ▸ change)).1⟩

theorem IV43Pain (D : LocalPleasureLaws F S A P L H B C)
    (w : F.M.Case) (h e g : F.M.Thing)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (entry : B.inCase w h e) (passive : F.V.core.affect.Suffers h e)
    (pleasure : D.localizedPleasure w h e)
    (suppression : C.checked w h e ∨ C.removed w h e)
    (identifiesCounterAsPain : ∀ i z, C.fromBodilyIdea w h i z →
      C.affectOpposite w h z e → C.affectStronger w h z e → D.painInThisCase w h z) :
    ∃ z, D.painInThisCase w h z ∧ D.recoveredCapacity w h z e ∧ D.indirectlyUseful w h z e := by
  obtain ⟨b,_,_,_,i,z,own,_,_,_,_,_,_,source,opposite,stronger⟩ :=
    F.asAgency.IV07 S H F.V.evaluation P L B C w h e g hh fh hg entry passive suppression
  have pain := identifiesCounterAsPain i z source opposite stronger
  have retained := D.sameSuppressionByPainCanRetainCapacity w h b e z own pleasure pain opposite stronger suppression
  exact ⟨z,pain,retained,D.retainedCapacityMakesThisPainIndirectlyUseful w h z e retained⟩

/-- Recovery is witnessed for a determinate input on the same body,
not identified with lower passion pressure. -/
def NamedInputRecovered (b lo hi : F.M.Thing) (o : F.M.Operation) : Prop :=
  A.inputAt b hi o ∧ ¬ A.inputAt b lo o

theorem IV43PainWithNamedInput
    (D : LocalPleasureLaws F S A P L H B C)
    (w : F.M.Case) (h e g b lo hi : F.M.Thing) (o : F.M.Operation)
    (hh : F.N.human h) (fh : F.M.FiniteDeterminate h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (entry : B.inCase w h e) (passive : F.V.core.affect.Suffers h e)
    (pleasure : D.localizedPleasure w h e)
    (suppression : C.checked w h e ∨ C.removed w h e)
    (identifiesCounterAsPain : ∀ i z, C.fromBodilyIdea w h i z →
      C.affectOpposite w h z e → C.affectStronger w h z e → D.painInThisCase w h z)
    (trace : ∀ z, D.painInThisCase w h z → D.recoveredCapacity w h z e →
      A.changesFromTo b z lo hi ∧ F.NamedInputRecovered A b lo hi o) :
    ∃ z, D.painInThisCase w h z ∧ D.indirectlyUseful w h z e ∧ F.N.directMindObject h b ∧
      A.changesFromTo b z lo hi ∧ F.NamedInputRecovered A b lo hi o := by
  obtain ⟨z,pain,retained,useful⟩ :=
    F.IV43Pain S A P L H B C D w h e g hh fh hg entry passive pleasure suppression identifiesCounterAsPain
  exact ⟨z,pain,useful,own,trace z pain retained⟩

end EthicaClosed.ThroughIVAgency
