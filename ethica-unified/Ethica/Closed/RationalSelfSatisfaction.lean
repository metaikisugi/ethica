import Ethica.Closed.ActiveFavor
import Ethica.Closed.SelfContemplation

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII EthicaPartIV ThroughIIConstitution
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
  (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)

structure SatisfactionComparison
    (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
    (C : ContemplationOfPower F A E D S) where
  understandingOfOwnPower : F.M.Thing → F.M.Idea → F.M.Operation → F.M.Time → Prop
  originatesThrough : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Time → Prop
  notAbove : F.M.Thing → F.M.Thing → Prop
  linksThisContemplationToItsIdea :
    ∀ h i o x t, understandingOfOwnPower h i o t →
      C.fromContemplation h o x t → originatesThrough h i x t

def SelfSatisfaction
    (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
    (C : ContemplationOfPower F A E D S)
    (h x : F.M.Thing) (t : F.M.Time) : Prop :=
  F.Felt A E D h x t .joy ∧ ∃ o, C.attendsToOwnPower h o t ∧ C.fromContemplation h o x t

variable {S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge}
  {C : ContemplationOfPower F A E D S}

def SatisfactionThroughReason (P : SatisfactionComparison F A E D S C) (V : KnowledgeRoutes F.N)
    (h x : F.M.Thing) (t : F.M.Time) : Prop :=
  ∃ i, IsKind F.N V h i .second ∧ P.originatesThrough h i x t

structure SatisfactionRanking (P : SatisfactionComparison F A E D S C) (V : KnowledgeRoutes F.N) where
  equallyClear : F.M.Operation → F.M.Operation → Prop
  comparison :
    ∀ h i o p t, P.understandingOfOwnPower h i o t → C.attendsToOwnPower h p t →
      equallyClear p o ∨ C.clearer o p
  equalClarityNotAbove :
    ∀ h o p x y t, equallyClear p o → C.fromContemplation h o x t →
      C.fromContemplation h p y t → P.notAbove y x
  strictForNonRational :
    ∀ h i o p y t, P.understandingOfOwnPower h i o t → C.fromContemplation h p y t →
      ¬ SatisfactionThroughReason F A E D P V h y t → C.clearer o p
  strictlyLowerIsNotAbove : ∀ x y, C.strongerJoy x y → P.notAbove y x
  strictlyLowerCannotBound : ∀ x y, C.strongerJoy x y → ¬ P.notAbove x y

/-- Excluding nonrational top-ranked episodes uses a strict
comparison, not uniqueness of the comparison witness. -/
theorem IV52TopRequiresRationalOrigin
    (P : SatisfactionComparison F A E D S C) (V : KnowledgeRoutes F.N)
    (K : SatisfactionRanking F A E D P V)
    (h x y : F.M.Thing) (i : F.M.Idea) (o : F.M.Operation) (t : F.M.Time)
    (sameUnderstanding : P.understandingOfOwnPower h i o t)
    (observed : C.fromContemplation h o x t) (joy : F.Felt A E D h x t .joy)
    (content : SelfSatisfaction F A E D S C h x t)
    (hy : SelfSatisfaction F A E D S C h y t)
    (top : ∀ z, SelfSatisfaction F A E D S C h z t → P.notAbove z y) :
    SatisfactionThroughReason F A E D P V h y t := by
    apply Classical.byContradiction
    intro nr
    obtain ⟨joyY,p,_,fromP⟩ := hy
    have lt := K.strictForNonRational h i o p y t sameUnderstanding fromP nr
    have stronger := C.b53ClarityPreservesOrderOfJoy h p o y x t lt fromP observed joyY joy
    exact K.strictlyLowerCannotBound x y stronger (top x content)

theorem IV52 (P : SatisfactionComparison F A E D S C)
    (L : DerivationBridges F.N) (R : TruthBridges F.N) (T : ReflectedCertaintyLaws F.C R)
    (V : KnowledgeRoutes F.N) (K : SatisfactionRanking F A E D P V)
    (G : ScopedAgencyLaws F.affect) (W : EthicaPartIV.Vocabulary F.affect)
    (M : EthicaPartIV.PracticalEssence W F.conatus)
    (B : PracticalBridges W F.conatus M)
    (h g : F.M.Thing) (i : F.M.Idea) (ps : List F.M.Idea) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (derived : L.followsInMind ps i h)
    (grounds : ∀ p ∈ ps, F.N.perceivesOccurrenceIdea h p ∧ F.N.AdequateIdea p)
    (adequateHere : R.adequacyInMind i h) (here : T.hasTruthInThisPerspective h i)
    (finite : F.M.FiniteDeterminate (F.N.ideaMode i)) (reason : IsKind F.N V h i .second)
    (know : S.knowsSelf h) (attends : C.attendsToOwnPower h o t)
    (sameUnderstanding : P.understandingOfOwnPower h i o t)
    (sameCause : ∀ x, P.originatesThrough h i x t → G.causedThroughIdea h i x) :
    ∃ x, SelfSatisfaction F A E D S C h x t ∧ SatisfactionThroughReason F A E D P V h x t ∧
      F.affect.Acts h x ∧ T.certainOf h i ∧
      (∀ y, SelfSatisfaction F A E D S C h y t → P.notAbove y x) ∧
      (∀ y, SelfSatisfaction F A E D S C h y t →
        (∀ z, SelfSatisfaction F A E D S C h z t → P.notAbove z y) →
        SatisfactionThroughReason F A E D P V h y t) := by
  obtain ⟨seen,ad⟩ := F.C.II40 L h ps i human actual derived grounds
  have truth := F.C.II34 R h i human actual seen ad adequateHere
  have certain := (F.C.II43 R T h g i human actual hg finite seen truth here).1
  obtain ⟨x,observed,joy⟩ := C.b53RecognitionOfPowerIsAffirming h o t know attends
  have origin := P.linksThisContemplationToItsIdea h i o x t sameUnderstanding observed
  have active := (((F.asPracticalAgency G W M B).asAgency.III01 h i human actual seen).2
    x (sameCause x origin)).1 ad
  have content : SelfSatisfaction F A E D S C h x t := ⟨joy,o,attends,observed⟩
  refine ⟨x,content,⟨i,reason,origin⟩,active,certain,?_,?_⟩
  · rintro y ⟨joyY,p,attentionP,fromP⟩
    rcases K.comparison h i o p t sameUnderstanding attentionP with eq | lt
    · exact K.equalClarityNotAbove h o p x y t eq observed fromP
    · exact K.strictlyLowerIsNotAbove x y
        (C.b53ClarityPreservesOrderOfJoy h p o y x t lt fromP observed joyY joy)
  · intro y hy top
    exact F.IV52TopRequiresRationalOrigin A E D P V K h x y i o t
      sameUnderstanding observed joy content hy top

end EthicaClosed.ThroughIIIEmbodied
