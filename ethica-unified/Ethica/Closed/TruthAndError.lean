import Ethica.Closed.DurationKnowledge
import Ethica.PartII.II35ToII37

namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : EthicaClosed.ThroughIIConstitution)

/-- Agreement with the exact represented target precedes the truth
judgment. The truth conversion is not the converse of A6 supplied
for free: the current Core axiom only gives truth to agreement. -/
theorem II32 (R : TruthBridges F.N) (i : F.M.Idea) (full : R.referredToGodAsComplete i) :
    F.M.agreesWith i (F.M.ideatum i) ∧ F.M.isTrueIdea i := by
  have agrees := Extended.II32Agreement F.toThroughII.I F.toThroughII.II _
    R.agreementScope i full
  exact ⟨agrees,R.b32AgreementIsSufficientForTruthOnDivineScope i full agrees⟩

/-- The contradiction for a positive candidate uses agreement, not
II.32's additional implication from agreement to truth. -/
theorem II33 (R : TruthBridges F.N) : ¬ ∃ x i, R.positiveFormOfError x i :=
  Extended.II33FromAgreement F.toThroughII.I F.toThroughII.II _ _
    R.agreementScope R.errorScope

theorem II34 (R : TruthBridges F.N) (h : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (seen : F.N.perceivesOccurrenceIdea h i)
    (intrinsic : F.N.AdequateIdea i) (inThisMind : R.adequacyInMind i h) :
    F.M.isTrueIdea i := by
  have qua := ((Extended.II11c F.toThroughII.I F.toThroughII.II
    F.humanOrigin F.constitution F.partInIntellect h human actual).2 i).mpr seen
  exact (F.II32 R i (R.b34AdequateQuaMindBelongsToCompleteScope h i qua intrinsic inThisMind)).2

/-- Falsity has a positive phenomenal carrier but a lost correction.
The conclusion does not reverse the implication and does not make
every missing concept into an error. -/
theorem II35 (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (i : F.M.Idea) (h : F.M.Thing) (bad : E.judgmentFalseIn i h) :
    ¬ E.totalIgnoranceIn i h ∧ IncompleteJudgment F.N E i h := by
  have notIgnorance := X.b35FalseJudgmentNotPureIgnorance i h bad
  have partialKnowledge :=
    ((X.b35FalsityPartition i h bad).resolve_left
      (fun ⟨x,hx⟩ => F.II33 R ⟨x,i,hx⟩)).resolve_left notIgnorance
  exact ⟨notIgnorance,partialKnowledge⟩

/-- For either kind of judgment we compare the causal form of the
same idea-mode across one order. The law separating false from
complete judgment is semantic, not a difference of causal laws. -/
theorem II36 (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (i j : F.M.Idea) (h : F.M.Thing) (g : F.M.Thing) (hg : F.M.God g)
    (ai : F.M.Exists (F.N.ideaMode i)) (aj : F.M.Exists (F.N.ideaMode j))
    (falseAt : E.judgmentFalseIn i h) (adequateAt : E.judgmentUsesCompleteScope j h)
    (w v : F.M.Case) (hw : F.M.isCase w) (hv : F.M.isCase v) (same : F.M.sameDivineOrder w v) :
    (F.M.InGod g (F.N.ideaMode i) ∧ F.M.InGod g (F.N.ideaMode j) ∧
      ∃ a, F.M.thoughtAttribute a ∧
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode i) ∧
      F.toThroughII.explanation.explains g (.asAttribute a) (F.N.ideaMode j)) ∧
    (∀ k, k = i ∨ k = j →
      (F.M.existsIn w (F.N.ideaMode k) ↔ F.M.existsIn v (F.N.ideaMode k)) ∧
      ∀ o, F.M.DeterminateIn w (F.N.ideaMode k) o ↔ F.M.DeterminateIn v (F.N.ideaMode k) o) ∧
    E.particularMindView i h ∧ F.M.isTrueIdea j := by
  have comesFromSameAttribute := F.reflectionSharesThoughtAttribute g hg i j ai aj
  let I := F.toThroughII.I
  have ac := I.property.b13ActualCaseAdmissible
  obtain ⟨d,hd,actualD,each,_⟩ := EthicaPartI.Extended.I15 I
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 I
  have sameGod := (unique d (actualD _ ac) hd.1).trans
    (unique g (EthicaPartI.Extended.I11GivenCandidate I g hg _ ac) hg.1).symm
  have inside (k : F.M.Idea) (existsK : F.M.Exists (F.N.ideaMode k)) :
      F.M.InGod g (F.N.ideaMode k) := sameGod ▸ (each _ existsK).1
  obtain ⟨_,_,fixed⟩ := EthicaPartI.Extended.I29 F.toThroughII.I
  have actual (k : F.M.Idea) (choice : k = i ∨ k = j) : F.M.Exists (F.N.ideaMode k) := by
    rcases choice with eq | eq
    · exact eq.symm ▸ ai
    · exact eq.symm ▸ aj
  have partialChoice := X.b36NonDivineFalseJudgmentUsesParticularScope i h falseAt (fun full =>
    X.b36TrueIdeaInCompleteJudgmentExcludesFalsity i h full
      (F.II32 R i (X.b36CompleteJudgmentUsesDivineIdea i h full)).2 falseAt)
  have fullTruth := (F.II32 R j (X.b36CompleteJudgmentUsesDivineIdea j h adequateAt)).2
  exact ⟨⟨inside i ai,inside j aj,comesFromSameAttribute⟩,fun k choice =>
    ⟨(fixed _ (actual k choice) w v hw hv same).1,
      fun o => ((fixed _ (actual k choice) w v hw hv same).2 o).1⟩,partialChoice,fullTruth⟩

end EthicaClosed.ThroughIIConstitution

#print axioms EthicaClosed.ThroughIIConstitution.II32
#print axioms EthicaClosed.ThroughIIConstitution.II33
#print axioms EthicaClosed.ThroughIIConstitution.II34
#print axioms EthicaClosed.ThroughIIConstitution.II35
#print axioms EthicaClosed.ThroughIIConstitution.II36
