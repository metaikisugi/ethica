import Ethica.Closed.ScopedAgency
import Ethica.Closed.TruthAndError
import Ethica.PartIV.TruthAndPassion

namespace EthicaClosed
open EthicaPartII EthicaPartIII

structure PositiveContentLaws (F : ThroughIIIAgency)
    (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) where
  positiveIn : F.M.Thing → F.M.Idea → Prop
  erasedByTruthAsSuch : F.M.Thing → F.M.Idea → F.M.Thing → Prop
  divineScopeForPositiveContent :
    ∀ h i p, IncompleteJudgment F.N E i h → positiveIn p i →
      R.referredToGodAsComplete i
  erasureWouldBeInternalDestruction :
    ∀ h i p, positiveIn p i → F.M.isTrueIdea i → erasedByTruthAsSuch h i p →
      F.M.Exists p ∧ F.layer.conatus.destroys p p ∧ F.layer.conatus.remainsWithin p p

structure DependenceAtEffect (F : ThroughIIIAgency) where
  naturalPart : F.M.Thing → Prop
  cannotBeConceivedAloneAt : F.M.Thing → F.M.Thing → Prop
  partialNaturalCause :
    ∀ h e, F.N.human h → F.layer.affect.causallyContributes h e →
      ¬ F.layer.affect.clearFromCauseAlone h e →
      naturalPart h ∧ cannotBeConceivedAloneAt h e

/-- IV's axiom about a stronger destroyer does not require a numerical scale.
The relation expresses capability to destroy, not an actual event. -/
structure QualitativeExternalPower (F : ThroughIIIAgency)
    (V : EthicaPartIV.Vocabulary F.layer.affect) where
  stronger : F.M.Thing → F.M.Thing → Prop
  canDestroy : F.M.Thing → F.M.Thing → Prop
  noSelfComparison : ∀ x, ¬ stronger x x
  extendStronger : ∀ x y z, stronger x y → stronger y z → stronger x z
  strongerDestroyer : ∀ x, V.eligibleSingular x →
    ∃ y, V.eligibleSingular y ∧ stronger x y ∧ canDestroy y x

namespace ThroughIIIAgency
variable (F : ThroughIIIAgency)

structure ConstitutionalContext where
  finite : FiniteIdeaBridges F.N
  occurrence : ObjectOccurrenceBridges F.N
  body : MindBodyBridges F.N

def atConstitution (K : ConstitutionalContext F) : ThroughIIConstitution :=
  ⟨F.layer.toThroughII,F.individuals,F.constitution,F.mentalPart,K.finite,K.occurrence,K.body⟩

/-- Common kernel of IV.1's argument. The idea's complete reading and
the actual bearer of its positive content are separate inputs. -/
theorem IV01PositiveInTrueScope (R : TruthBridges F.N) (E : ErrorVocabulary F.N R)
    (L : PositiveContentLaws F R E) (h : F.M.Thing) (i : F.M.Idea) (p : F.M.Thing)
    (positive : L.positiveIn p i) (truth : F.M.isTrueIdea i) :
    ¬ L.erasedByTruthAsSuch h i p := by
  intro erased
  obtain ⟨actual,destroys,internal⟩ := L.erasureWouldBeInternalDestruction h i p positive truth erased
  exact F.layer.III04 p p actual destroys internal

theorem IV01 (K : ConstitutionalContext F) (R : TruthBridges F.N) (E : ErrorVocabulary F.N R) (X : ErrorBridges F.N E)
    (L : PositiveContentLaws F R E) (h : F.M.Thing) (i : F.M.Idea)
    (bad : E.judgmentFalseIn i h) :
    ∀ p, L.positiveIn p i → ¬ L.erasedByTruthAsSuch h i p := by
  have incomplete := ((F.atConstitution K).II35 R E X i h bad).2
  intro p hp
  have truth := ((F.atConstitution K).II32 R i (L.divineScopeForPositiveContent h i p incomplete hp)).2
  exact F.IV01PositiveInTrueScope R E L h i p hp truth

theorem IV02 (L : DependenceAtEffect F) (h e : F.M.Thing) (human : F.N.human h)
    (passive : F.layer.affect.Suffers h e) :
    (F.layer.affect.effectIn e h ∨ F.M.EffectFollowsFromNature h e) ∧
      L.naturalPart h ∧ L.cannotBeConceivedAloneAt h e :=
  ⟨passive.1,L.partialNaturalCause h e human passive.2.1 passive.2.2⟩

theorem IV03 (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (x : F.M.Thing) (singular : V.eligibleSingular x) :
    (∃ y, V.eligibleSingular y ∧ y ≠ x ∧ P.stronger x y ∧ P.canDestroy y x) ∧
      (∀ y, V.eligibleSingular y → (y = x ∨ P.stronger x y) →
        ∃ z, V.eligibleSingular z ∧ P.stronger y z ∧ P.stronger x z ∧ P.canDestroy z y) := by
  obtain ⟨y, hy, more, destroys⟩ := P.strongerDestroyer x singular
  refine ⟨⟨y,hy,fun h => P.noSelfComparison x (h ▸ more),more,destroys⟩,?_⟩
  intro y hy reaches
  obtain ⟨z, hz, step, destroysYZ⟩ := P.strongerDestroyer y hy
  refine ⟨z,hz,step,?_,destroysYZ⟩
  rcases reaches with same | strict
  · exact same ▸ step
  · exact P.extendStronger x y z strict step

end ThroughIIIAgency
end EthicaClosed
