import Ethica.Closed.ModalComparativePresence

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII

variable {Context : Type _} (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
    (V : TemporalImageCore F A) (D : ComparativeImageLaws F A V Context)
    (W : EthicaPartIV.Vocabulary F.affect) (L : ModalComparisonLaws F A V D W)

structure RememberedComparisonLaws where
  remembersAsPast : F.M.Thing → F.M.Thing → F.M.Time → Context → Prop
  rememberedPastSupportsExistence :
    ∀ h e i t a, remembersAsPast h e t a → A.imagination.remembersAt h e t →
      A.imagination.presentsAsHere h e i t → L.supportsExistenceByImage h e t a

theorem IV13 (S : RememberedComparisonLaws F A V D W L)
    (B : AssociationBridges A.humanBody A.imagination)
    (h g b d e : F.M.Thing) (t : F.M.Time) (a c : Context)
    (human : F.N.human h) (actual : F.M.Exists h) (god : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (distinct : e ≠ d) (learned : LearnedTogether A.humanBody A.imagination b d e)
    (cue : A.imagination.returnedFromTrace b d t)
    (openForRecall : ¬ A.imagination.blocksPresence h e t)
    (past : S.remembersAsPast h e t a) (contingent : W.ContingentByEssence e)
    (contingentView : L.imaginedContingent h e t c)
    (kA : L.knowsNotNow h e t a) (kC : L.knowsNotNow h e t c) :
    ∃ o i, F.N.occurrenceRepresentedBy i b o ∧ A.imagination.remembersAt h e t ∧
      A.imagination.presentsAsHere h e i t ∧
      (D.attends h e i t a ∧ D.attends h e i t c → D.otherwiseComparable h e i t a c →
        D.strongerAffect h i t a c) := by
  have recalled := F.C.II18 A B h g b d human actual god own t cue e body distinct learned openForRecall
  obtain ⟨o,aff⟩ := B.b18ReplayOfOneCuesOtherDisposition b d e t learned (Ne.symm distinct) cue
  obtain ⟨i,rep,_,_,here⟩ := F.C.II17 A h g b e human actual god own body o t aff openForRecall
  have support := S.rememberedPastSupportsExistence h e i t a past recalled here
  have noSupport := L.noSupportWithUndecidedEssence h e t c contingent contingentView
  have less := L.supportLessExcludingWithSharedAbsence h e t a c kA kC support noSupport
  exact ⟨o,i,rep,recalled,here,
    fun both same => (F.IV09Compare A V D h b e o i t a c rep here both same less).2⟩

end EthicaClosed.ThroughIIIEmbodied
