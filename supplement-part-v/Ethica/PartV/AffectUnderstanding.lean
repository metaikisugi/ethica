import Ethica.PartV.Core

namespace EthicaPartV
open EthicaPartII EthicaPartIII

variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {A : EthicaPartIII.Vocabulary N} {V : EthicaPartIV.Vocabulary A}

structure AffectOrder (R : Vocabulary V) where
  bodilyConnection : M.Thing → M.Thing → M.Thing → Prop
  localMentalConnection : M.Thing → M.Idea → M.Idea → Prop
  bodilyLocalizesCause : ∀ h c y, bodilyConnection h c y ↔ M.causes c (.existence y)
  mentalLocalizesConnection : ∀ h i j, localMentalConnection h i j ↔ N.ideaConnection i j

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : EthicaPartIII.Vocabulary T.val.val} {V : EthicaPartIV.Vocabulary A} {R : Vocabulary V}

theorem V01 (L : AffectOrder R) (A₀ : AttrDeterminationBridges T.val.val)
    (h b c y : S.val.val.Thing) (i j : S.val.val.Idea) (o : S.val.val.Operation)
    (ri : S.val.val.ideatum i = .existence c) (rj : S.val.val.ideatum j = .existence y)
    (body : T.val.val.Body b) (ab : S.val.val.Exists b) (ai : S.val.val.Exists (T.val.val.ideaMode i)) :
    (L.localMentalConnection h i j ↔ L.bodilyConnection h c y) ∧
    ¬ A₀.bodyDeterminesThinking b i ∧ ¬ A₀.thinkingDeterminesBody i b o :=
  ⟨(L.mentalLocalizesConnection h i j).trans
      ((EthicaPartII.Extended.II07 S T c y i j ri rj).symm.trans (L.bodilyLocalizesCause h c y).symm),
    EthicaPartIII.Extended.III02 S T A₀ b i o body ab ai⟩

theorem V03 (U : AgencyBridges T.val.val A)
    (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val) (P : MindPartBridges T.val.val)
    (h e : S.val.val.Thing) (i j : S.val.val.Idea) (o : S.val.val.Operation)
    (human : T.val.val.human h) (actual : S.val.val.Exists h)
    (reflectsOnThisAffect : T.val.val.occurrenceRepresentedBy j e o)
    (adequate : T.val.val.AdequateIdea j) (present : T.val.val.perceivesOccurrenceIdea h j)
    (sameEffect : T.val.val.occurrenceRepresentedBy j e o → U.causedThroughIdea h i e → T.val.val.AdequateIdea j →
      U.causedThroughIdea h j e)
    (original : U.causedThroughIdea h i e) :
    A.Acts h e ∧ ¬ A.Suffers h e := by
  have cause := sameEffect reflectsOnThisAffect original adequate
  have activity := ((EthicaPartIII.Extended.III01 S T A U H B P h human actual j present).2 e cause).1 adequate
  exact ⟨activity,fun suffers => A.actionAndPassionCannotBeSameEffectInSameScope h e activity suffers⟩

theorem V04 (W : BodyMotion T.val.val) (L : InteractionLaws W)
    (C : AffectionContent W) (G : CommonalityVocabulary T.val.val)
    (K : CommonNotionBridges T.val.val G C)
    (family : S.val.val.Thing → Prop) (a b e h : S.val.val.Thing)
    (o : S.val.val.Operation) (i : S.val.val.Idea)
    (shared : CommonInFamily T.val.val G family a) (fb : family b) (fe : family e)
    (joint : W.jointlyDeterminesEffect b e o) (relevant : K.actsThroughFeature b e o a)
    (repr : T.val.val.occurrenceRepresentedBy i b o) (seen : T.val.val.perceivesOccurrenceIdea h i) :
    ∃ k, K.isIdeaOfFeature k a ∧ T.val.val.perceivesOccurrenceIdea h k ∧ T.val.val.AdequateIdea k :=
  EthicaPartII.Extended.II38AtAffection S T W L C G K family a b e h o i shared fb fe joint relevant repr seen

theorem V04c (W : BodyMotion T.val.val) (L : InteractionLaws W)
    (C : AffectionContent W) (G : CommonalityVocabulary T.val.val)
    (K : CommonNotionBridges T.val.val G C)
    (family : S.val.val.Thing → Prop) (a b e h episode : S.val.val.Thing)
    (o : S.val.val.Operation) (i : S.val.val.Idea) (t u : S.val.val.Time)
    (affect : A.Affect b episode i t u)
    (shared : CommonInFamily T.val.val G family a) (fb : family b) (fe : family e)
    (joint : W.jointlyDeterminesEffect b e o) (relevant : K.actsThroughFeature b e o a)
    (repr : T.val.val.occurrenceRepresentedBy i b o) (seen : T.val.val.perceivesOccurrenceIdea h i) :
    A.ideaOfModification i episode ∧
      ∃ k, K.isIdeaOfFeature k a ∧ T.val.val.perceivesOccurrenceIdea h k ∧ T.val.val.AdequateIdea k :=
  ⟨affect.2.2,V04 S T W L C G K family a b e h o i shared fb fe joint relevant repr seen⟩

end Extended

section
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W} {J : ImaginationVocabulary Q}
variable {E : AffectiveRecall J} {D : AssociatedPower E}

def LoveByEpisode (D : AssociatedPower E) (h source e : M.Thing) (t : M.Time) : Prop :=
  D.Benefit h e t ∧ E.attributesExternally h source e t
def HateByEpisode (D : AssociatedPower E) (h source e : M.Thing) (t : M.Time) : Prop :=
  D.Harm h e t ∧ E.attributesExternally h source e t

theorem V02 (h source e : M.Thing) (t : M.Time)
    (noLongerAttributed : ¬ E.attributesExternally h source e t)
    (waveringFromThisAttribution : Prop)
    (waveringRequiresSameSource : waveringFromThisAttribution →
      E.attributesExternally h source e t) :
    ¬ LoveByEpisode D h source e t ∧ ¬ HateByEpisode D h source e t ∧ ¬ waveringFromThisAttribution :=
  ⟨fun love => noLongerAttributed love.2,fun hate => noLongerAttributed hate.2,
    fun wavers => noLongerAttributed (waveringRequiresSameSource wavers)⟩

/-- A gradation of cognitive access needs its own matched comparison rule;
    the on/off statement in V.3 does not itself entail strict gradation. -/
theorem V03c (knowledge control remainingPassivity : M.Time → Nat)
    (s t : M.Time) (more : knowledge s < knowledge t)
    (up : knowledge s < knowledge t → control s < control t)
    (down : control s < control t → remainingPassivity t < remainingPassivity s) :
    control s < control t ∧ remainingPassivity t < remainingPassivity s :=
  ⟨up more,down (up more)⟩

theorem anotherEpisodeCanKeepTheSameAttribution :
    ∃ enjoys attributed : Bool → Prop, ¬ attributed false ∧ ∃ e, enjoys e ∧ attributed e :=
  ⟨fun _ => True,fun e => e = true,by decide,⟨true,trivial,rfl⟩⟩

theorem adequateReflectionDoesNotByItselfMakeActivityAdequate :
    ∃ reflects active : Bool → Prop, reflects true ∧ ¬ active true :=
  ⟨fun _ => True,fun _ => False,trivial,id⟩
end

end EthicaPartV
#print axioms EthicaPartV.Extended.V01
#print axioms EthicaPartV.V02
#print axioms EthicaPartV.Extended.V03
#print axioms EthicaPartV.Extended.V04
#print axioms EthicaPartV.V03c
#print axioms EthicaPartV.Extended.V04c
