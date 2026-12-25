import Ethica.Closed.Persistence
import Ethica.Closed.FormalIdeas
import Ethica.Closed.ConstitutivePerception
import Ethica.Closed.CrossAttributeScope

namespace EthicaClosed
open EthicaPartII EthicaPartIII

/-- An effect of an idea's formal mode has an explanation at the
level of a perceiving mind. The effect in that explanation is not
definitionally the global formal-mode effect. -/
structure ScopedAgencyLaws {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
    (A : EthicaPartIII.Vocabulary N) where
  mentalRealization : M.Thing → M.Idea → M.Thing → M.Thing → Prop
  adequateScope : M.Thing → M.Idea → Prop
  widenedScope : M.Thing → M.Idea → Prop
  perceptIsActual : ∀ h i, N.perceivesOccurrenceIdea h i → M.Exists (N.ideaMode i)
  realizeFormalEffect :
    ∀ h i f, N.divineIdeaQuaMind i h → M.EffectFollowsFromNature (N.ideaMode i) f →
      ∃ e, mentalRealization h i f e
  sufficientScope :
    ∀ h i, N.divineIdeaQuaMind i h → N.AdequateIdea i → adequateScope h i
  insufficientScope :
    ∀ h i, N.divineIdeaQuaMind i h → ¬ N.AdequateIdea i → widenedScope h i
  adequateRealization :
    ∀ h i f e, mentalRealization h i f e → adequateScope h i →
      M.EffectFollowsFromNature h e ∧ A.causallyContributes h e ∧ A.clearFromCauseAlone h e
  partialRealization :
    ∀ h i f e, mentalRealization h i f e → widenedScope h i →
      (A.effectIn e h ∨ M.EffectFollowsFromNature h e) ∧
        A.causallyContributes h e ∧ ¬ A.clearFromCauseAlone h e

def ScopedAgencyLaws.causedThroughIdea {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
    {A : EthicaPartIII.Vocabulary N} (L : ScopedAgencyLaws A)
    (h : M.Thing) (i : M.Idea) (e : M.Thing) : Prop :=
  ∃ f, M.EffectFollowsFromNature (N.ideaMode i) f ∧ L.mentalRealization h i f e

structure ThroughIIIAgency extends ThroughIIIPersistence where
  agency : ScopedAgencyLaws toThroughIIIPersistence.affect
  individuals : HumanEssenceBridges toThroughIIIPersistence.toThroughII.II.val.val
  constitution : MindConstitutionBridges toThroughIIIPersistence.toThroughII.II.val.val
  mentalPart : MindPartBridges toThroughIIIPersistence.toThroughII.II.val.val

namespace ThroughIIIAgency

variable (F : ThroughIIIAgency)
abbrev layer := F.toThroughIIIPersistence
abbrev M := F.layer.toThroughII.I.val.val
abbrev N := F.layer.toThroughII.II.val.val

theorem III01 (h : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (seen : F.N.perceivesOccurrenceIdea h i) :
    (∃ e, F.agency.causedThroughIdea h i e) ∧
    ∀ e, F.agency.causedThroughIdea h i e →
      (F.N.AdequateIdea i → F.layer.affect.Acts h e) ∧
      (¬ F.N.AdequateIdea i → F.layer.affect.Suffers h e) := by
  have qua := ((EthicaPartII.Extended.II11c F.layer.toThroughII.I F.layer.toThroughII.II
    F.individuals F.constitution F.mentalPart h human actual).2 i).mpr seen
  obtain ⟨f,formal⟩ := EthicaPartI.Extended.I36 F.layer.toThroughII.I
    (F.N.ideaMode i) (F.agency.perceptIsActual h i seen)
  obtain ⟨e,realized⟩ := F.agency.realizeFormalEffect h i f qua formal
  refine ⟨⟨e,f,formal,realized⟩,?_⟩
  intro y fromIdea
  obtain ⟨j,_,r⟩ := fromIdea
  exact ⟨fun ok => F.agency.adequateRealization h i j y r (F.agency.sufficientScope h i qua ok),
    fun bad => F.agency.partialRealization h i j y r (F.agency.insufficientScope h i qua bad)⟩

/-- Every actual idea traced to a specified effect has the matching
adequacy status. This does not assert that a trace exists, and does
not quantify over causes not represented as these actual traces. -/
theorem III03AtEachActualOrigin (h e : F.M.Thing) (i : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seen : F.N.perceivesOccurrenceIdea h i) (fromIdea : F.agency.causedThroughIdea h i e) :
    (F.layer.affect.Acts h e ↔ F.N.AdequateIdea i) ∧
    (F.layer.affect.Suffers h e ↔ ¬ F.N.AdequateIdea i) := by
  obtain ⟨act,passive⟩ := (F.III01 h i human actual seen).2 e fromIdea
  exact ⟨⟨fun actNow => Classical.byContradiction (fun bad =>
    F.layer.affect.actionAndPassionCannotBeSameEffectInSameScope h e actNow (passive bad)),act⟩,
    ⟨fun passiveNow ok =>
      F.layer.affect.actionAndPassionCannotBeSameEffectInSameScope h e (act ok) passiveNow,passive⟩⟩

/-- Classification of a proximate origin once it is identified. The
II.15 composition-to-origin step is a separate proof obligation;
this does not assert that every act has already been classified. -/
theorem III03Located (h e : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h)
    (origin : ∃ i, F.N.perceivesOccurrenceIdea h i ∧ F.agency.causedThroughIdea h i e) :
    (F.layer.affect.Acts h e → ∃ i, F.N.perceivesOccurrenceIdea h i ∧
      F.agency.causedThroughIdea h i e ∧ F.N.AdequateIdea i) ∧
    (F.layer.affect.Suffers h e → ∃ i, F.N.perceivesOccurrenceIdea h i ∧
      F.agency.causedThroughIdea h i e ∧ ¬ F.N.AdequateIdea i) := by
  obtain ⟨i,seen,fromIdea⟩ := origin
  have classify := F.III03AtEachActualOrigin h e i human actual seen fromIdea
  exact ⟨fun actNow => ⟨i,seen,fromIdea,classify.1.mp actNow⟩,
    fun passiveNow => ⟨i,seen,fromIdea,classify.2.mp passiveNow⟩⟩

structure ScopedProximateOriginLaws (F : ThroughIIIAgency)
    {W : BodyMotion F.N} (Q : HumanBodyVocabulary W) (C : IdeaCompositionBridges Q) where
  proximateMentalEffect : F.M.Thing → F.M.Thing → Prop
  locatesOrigin :
    ∀ h b j e, F.N.primaryIdeaFor j h → F.M.ideatum j = .existence b →
      AtLeast F.M.Idea Q.minDiversity (C.ideaProperPartOf · j) →
      proximateMentalEffect h e →
      ∃ i, F.N.perceivesOccurrenceIdea h i ∧ F.agency.causedThroughIdea h i e

/-- II.15 and the shared composition-to-origin rule identify a
finite mind's operative origin, then III.1 classifies the same
episode. The link from composition to proximate origin is a
supplement, not a consequence of cardinality alone. -/
theorem III03
    (B : FiniteIdeaBridges F.N) (O : ObjectOccurrenceBridges F.N)
    (D : MindBodyBridges F.N) (K : ContainmentBridges F.N)
    (W : BodyMotion F.N) (Q : HumanBodyVocabulary W) (L : SixBodyPostulates Q)
    (C : IdeaCompositionBridges Q)
    (R : ScopedProximateOriginLaws F Q C)
    (h g : F.M.Thing) (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g) :
    ∀ e, R.proximateMentalEffect h e →
      (F.layer.affect.Acts h e → ∃ i, F.N.perceivesOccurrenceIdea h i ∧
        F.agency.causedThroughIdea h i e ∧ F.N.AdequateIdea i) ∧
      (F.layer.affect.Suffers h e → ∃ i, F.N.perceivesOccurrenceIdea h i ∧
        F.agency.causedThroughIdea h i e ∧ ¬ F.N.AdequateIdea i) := by
  let layer : ThroughIIConstitution :=
    ⟨F.layer.toThroughII,F.individuals,F.constitution,F.mentalPart,B,O,D⟩
  obtain ⟨b,j,_,_,primary,rep,_,ideas,sections,_,distinct⟩ :=
    layer.II15 K W Q L C h g human actual hg
  exact fun e prox => F.III03Located h e human actual
    (R.locatesOrigin h b j e primary rep ⟨ideas,fun a => (sections a).2.2,distinct⟩ prox)

end ThroughIIIAgency

namespace ThroughII
variable (F : ThroughII)

/-- II.6 yields uniqueness of the assigned formal attribute for one
actual mode on this reading. This is not identity of what two modes
express under different attributes. -/
theorem sameActualModeHasSameAssignedAttribute (g x : F.M.Thing) (a b : F.M.Attribute)
    (hg : F.M.God g) (actual : F.M.Exists x) (mode : F.M.Mode x)
    (ga : F.M.AttributeOf a g) (gb : F.M.AttributeOf b g)
    (xa : F.M.ofAttribute x a) (xb : F.M.ofAttribute x b) : a = b := by
  have throughA := F.II06 g x a hg actual mode ga xa
  have throughB := F.II06 g x b hg actual mode gb xb
  exact Classical.byContradiction (fun ne => throughA.2.1 b (Ne.symm ne) throughB.1)

/-- A model retaining an actual bodily bearer and an act of thought
at one formal coordinate cannot also satisfy distinct attributes.
Same represented thing and same formal mode must stay distinct. -/
theorem actualBodyNotAnActOfThoughtOnThisReading
    (R : AttrDeterminationBridges F.N) (x : F.M.Thing)
    (body : F.N.Body x) (actual : F.M.Exists x) :
    ¬ F.M.ActOfThought x := by
  intro thinking
  obtain ⟨mode,g,a,hg,ga,extension,xa,_⟩ := body
  obtain ⟨d,hd,_,inGod,_⟩ := EthicaPartI.Extended.I15 F.I
  obtain ⟨_,_,_,unique⟩ := EthicaPartI.Extended.I14c1 F.I
  have ac := F.I.property.b13ActualCaseAdmissible
  have dg := (unique d (EthicaPartI.Extended.I11GivenCandidate F.I d hd _ ac) hd.1).trans
    (unique g (EthicaPartI.Extended.I11GivenCandidate F.I g hg _ ac) hg.1).symm
  have conceived := (inGod x actual).2
  obtain ⟨b,gb,thought,xb⟩ := F.I.property.b31ActIsUnderThoughtAttribute g x hg actual
    thinking mode (dg ▸ conceived)
  exact R.b02AttributesDistinct b a thought extension
    (F.sameActualModeHasSameAssignedAttribute g x a b hg actual mode ga gb xa xb).symm

/-- The idea may represent this very body. Its formal mode still
does not coincide with the body's formal coordinate. -/
theorem representedBodyAndIdeaModeStayDistinct
    (R : AttrDeterminationBridges F.N) (b : F.M.Thing) (i : F.M.Idea)
    (body : F.N.Body b) (actualBody : F.M.Exists b)
    (actualIdea : F.M.Exists (F.N.ideaMode i))
    (target : F.M.ideatum i = .existence b) :
    F.M.ideatum i = .existence b ∧ F.N.ideaMode i ≠ b := by
  obtain ⟨mode,g,a,hg,ga,extension,ba,_⟩ := body
  obtain ⟨c,thought,formal,_,_⟩ := F.II05 g i hg actualIdea
  have distinct := R.b02AttributesDistinct c a thought extension
  have exclusivelyBody := (F.II06 g b a hg actualBody mode ga ba).2.2
  refine ⟨target,fun eq => ?_⟩
  have eqAttr := exclusivelyBody (.asAttribute c) (eq ▸ formal)
  exact distinct (FormalReason.asAttribute.inj eqAttr)

theorem III02 (R : AttrDeterminationBridges F.N)
    (b : F.M.Thing) (i : F.M.Idea) (o : F.M.Operation)
    (body : F.N.Body b) (ab : F.M.Exists b) (ai : F.M.Exists (F.N.ideaMode i)) :
    ¬ R.bodyDeterminesThinking b i ∧ ¬ R.thinkingDeterminesBody i b o := by
  obtain ⟨mode,g,a,hg,ga,extension,ba,bexp⟩ := body
  obtain ⟨c,thought,thoughtExplains,onlyThought,_⟩ := F.II05 g i hg ai
  have ne := R.b02AttributesDistinct c a thought extension
  have onlyBody := (EthicaPartII.Extended.II06 F.I F.II g b a hg ab mode ga ba).2
  obtain ⟨_,eq,formal⟩ := F.explanation.mediated g _ _
    (F.II.property.b05ActualFormalIdeaIsAParticularThought i ai).1 thoughtExplains
  cases eq
  refine crossAttributeExclusion a c ne
    (fun attr => F.N.formalCauseAsAttribute g attr (.existence (F.N.ideaMode i)))
    (fun attr => F.N.formalCauseAsAttribute g attr (.existence b)) _ _ ?_ onlyBody ?_ ?_
  · intro attr source
    have explained := F.explanation.realize g attr _
      (F.II.property.b05ActualFormalIdeaIsAParticularThought i ai).1 source
    exact FormalReason.asAttribute.inj (onlyThought _ explained)
  · exact R.b02CrossEffectWouldUseBodyAttribute g b a i hg
        ⟨mode,g,a,hg,ga,extension,ba,bexp⟩ ga extension ba
  · exact R.b02ReverseEffectWouldUseThoughtAttribute g b c i o hg thought formal

end ThroughII
end EthicaClosed
#print axioms EthicaClosed.ThroughIIIAgency.III01
#print axioms EthicaClosed.ThroughIIIAgency.III03Located
#print axioms EthicaClosed.ThroughIIIAgency.III03
#print axioms EthicaClosed.ThroughII.III02

#print axioms EthicaClosed.ThroughII.actualBodyNotAnActOfThoughtOnThisReading

#print axioms EthicaClosed.ThroughII.representedBodyAndIdeaModeStayDistinct

#print axioms EthicaClosed.ThroughIIIAgency.III03AtEachActualOrigin
