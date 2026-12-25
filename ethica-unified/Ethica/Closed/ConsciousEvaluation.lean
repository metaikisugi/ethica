import Ethica.Closed.CounterPassion
import Ethica.Closed.ReflectivePerception

namespace EthicaClosed
open EthicaPartII

structure ConsciousEvaluationLaws (F : ThroughIIIAgency)
    (V : EthicaPartIV.Vocabulary F.layer.affect) where
  concerns : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Operation → Prop
  raisesCapacity : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  lowersCapacity : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  joyAs : F.M.Thing → F.M.Thing → F.M.Operation → F.M.Idea → Prop
  sadnessAs : F.M.Thing → F.M.Thing → F.M.Operation → F.M.Idea → Prop
  consciouslyUptakes : F.M.Thing → F.M.Idea → F.M.Idea → Prop
  warrantsUtilityAttribution : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  warrantsObstructionAttribution : F.M.Thing → F.M.Thing → F.M.Operation → Prop
  preservationAndCapacity :
    ∀ h e b o, concerns h e b o → F.layer.conatus.SameOperativeProfile h →
      (V.usefulTo h e ↔ raisesCapacity h b o) ∧
      ((∃ y, V.Good h y ∧ V.blocksHaving h e y) ↔ lowersCapacity h b o)
  demonstratedAttribution :
    ∀ h e b o, concerns h e b o →
      (V.certainlyKnowsUseful h e ↔ warrantsUtilityAttribution h e o) ∧
      ((∃ y, V.Good h y ∧ V.blocksHaving h e y ∧ V.certainlyKnowsObstruction h e y) ↔
        (∃ y, V.Good h y ∧ V.blocksHaving h e y) ∧ warrantsObstructionAttribution h e o)
  sameOccurrenceValence :
    ∀ h b o i, F.N.directMindObject h b → F.N.occurrenceRepresentedBy i b o →
      (raisesCapacity h b o ↔ joyAs h b o i) ∧ (lowersCapacity h b o ↔ sadnessAs h b o i)
  reflectiveUptakeAcrossSameOccurrence :
    ∀ h b o i k, F.N.directMindObject h b → F.N.occurrenceRepresentedBy i b o →
      F.N.perceivesOccurrenceIdea h i → F.M.ideatum k = .existence (F.N.ideaMode i) →
      F.N.perceivesOccurrenceIdea h k → consciouslyUptakes h i k

namespace ThroughIIIAgency
variable (F : ThroughIIIAgency) (K : F.ConstitutionalContext)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (B : ConsciousEvaluationLaws F V)

theorem IV08 (R : (F.atConstitution K).ReflectionLayer)
    (T : MetaperceptionBridges (F.atConstitution K).N R.links)
    (h g b e : F.M.Thing) (o : F.M.Operation) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g) (own : F.N.directMindObject h b)
    (occurs : F.N.objectOccurrence b o) (subject : B.concerns h e b o) :
    ∃ i k, F.N.occurrenceRepresentedBy i b o ∧ F.M.ideatum k = .existence (F.N.ideaMode i) ∧
      (V.Good h e ↔ B.joyAs h b o i ∧ B.consciouslyUptakes h i k ∧ B.warrantsUtilityAttribution h e o) ∧
      (V.Bad h e ↔ B.sadnessAs h b o i ∧ B.consciouslyUptakes h i k ∧ B.warrantsObstructionAttribution h e o) := by
  let C := F.atConstitution K
  obtain ⟨b',own',reflected⟩ := C.II22 R T h g human finite.1 god
  obtain ⟨u,_,_,_,_,_,_,unique,_⟩ := C.II13 h g human finite.1 god
  have same : b' = b := (unique b' own').trans (unique b own).symm
  obtain ⟨i,k,rep,_,seen,meta,_,_,_,seenMeta,_⟩ := reflected o (same.symm ▸ occurs)
  have sameOcc : F.N.occurrenceRepresentedBy i b o := same ▸ rep
  have conscious := B.reflectiveUptakeAcrossSameOccurrence h b o i k own sameOcc seen meta seenMeta
  obtain ⟨positive,negative⟩ := B.preservationAndCapacity h e b o subject (F.layer.III07 h finite).1
  obtain ⟨certain,obstruction⟩ := B.demonstratedAttribution h e b o subject
  obtain ⟨joy,sad⟩ := B.sameOccurrenceValence h b o i own sameOcc
  exact ⟨i,k,sameOcc,meta,
    ⟨fun good => ⟨joy.mp (positive.mp good.1),conscious,certain.mp good.2⟩,
      fun eval => ⟨positive.mpr (joy.mpr eval.1),certain.mpr eval.2.2⟩⟩,
    ⟨fun bad =>
      let resp := obstruction.mp bad
      ⟨sad.mp (negative.mp resp.1),conscious,resp.2⟩,
      fun eval => obstruction.mpr ⟨negative.mpr (sad.mpr eval.1),eval.2.2⟩⟩⟩

end ThroughIIIAgency
end EthicaClosed
