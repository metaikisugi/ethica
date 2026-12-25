import Ethica.Closed.AffectiveComparisons
import Ethica.PartIII.Reversal

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII

/-- The same stipulated external input is used in all comparisons.
The two ordering links are separate from how feelings are composed. -/
structure ReversalComparison (L W B Z H : Type) [LT L] [LT W] [LT B] [LT H] where
  priorEffort : L → W
  thwartedSadness : W → B
  combine : Z → B → H
  noPrior : L
  priorEffortStrict : ∀ a b, a < b → priorEffort a < priorEffort b
  thwartingStrict : ∀ a b, a < b → thwartedSadness a < thwartedSadness b
  combinesSameCauseStrictly : ∀ z a b, a < b → combine z a < combine z b

def ReversalComparison.outcome {L W B Z H : Type} [LT L] [LT W] [LT B] [LT H]
    (D : ReversalComparison L W B Z H) (z : Z) (l : L) : H :=
  D.combine z (D.thwartedSadness (D.priorEffort l))

theorem III38 {L W B Z H : Type} [LT L] [LT W] [LT B] [LT H]
    (D : ReversalComparison L W B Z H) (z : Z) {a b : L}
    (less : a < b) :
    D.outcome z a < D.outcome z b :=
  D.combinesSameCauseStrictly z _ _
    (III37 D.priorEffort D.thwartedSadness D.priorEffortStrict D.thwartingStrict less)

theorem III38AboveBaseline {L W B Z H : Type} [LT L] [LT W] [LT B] [LT H]
    (D : ReversalComparison L W B Z H) (z : Z) (b : L)
    (prior : D.noPrior < b) : D.outcome z D.noPrior < D.outcome z b :=
  III38 D z prior

/-- For a fixed assessment scale, one desire can outrank the other.
The represented availability of withholding is not an actual result. -/
theorem III39 {X Y Z : Type} [LT X] [LT Y] [LT Z] (impact : X → Y) (effort : Y → Z)
    (impactStrict : ∀ a b, a < b → impact a < impact b)
    (effortStrict : ∀ a b, a < b → effort a < effort b)
    (pursuit withholding : X) (alternativeRepresented : Prop) (available : alternativeRepresented)
    (largerExpectedLoss : pursuit < withholding) :
    alternativeRepresented ∧ effort (impact pursuit) < effort (impact withholding) :=
  ⟨available, III37 impact effort impactStrict effortStrict largerExpectedLoss⟩

variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)
variable (P : QualitativeParallelPower F) (R : QualitativeImageEffort F A P)
variable (V : ImaginedFates F A E D P R) (U : SocialImageTransfer F A E D P R V)
variable (K : ImitationConditions F A E D P R V U)

inductive DirectedTone | favorable | unfavorable

def DirectedTone.kind : DirectedTone → ImitatedKind
  | .favorable => .joy
  | .unfavorable => .sadness
def DirectedTone.direction : DirectedTone → Direction
  | .favorable => .joy
  | .unfavorable => .sadness

structure DirectReciprocity where
  depictsDirectedStance : F.M.Thing → F.M.Idea → F.M.Thing → F.M.Time → DirectedTone → Prop
  acceptsOwnCause : F.M.Thing → F.M.Thing → F.M.Time → Prop
  takesOtherAloneAsRemainingCause : F.M.Thing → F.M.Thing → F.M.Time → Prop
  b40MatchesResponseToRemainingCause :
    ∀ h b i e x t tone, depictsDirectedStance h i e t tone →
      K.responseOfSameKind b i x tone.kind → ¬ acceptsOwnCause h e t →
      takesOtherAloneAsRemainingCause h e t → U.depictsThroughCause h e x e t

variable (J : DirectReciprocity F A E D P R V U K)

theorem respondingToDirectedStance (h g b e y : F.M.Thing) (o : F.M.Operation)
    (t : F.M.Time) (tone : DirectedTone)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : K.similarBodies b e) (neutral : K.neutralToward h e t)
    (depicted : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      K.depictsAffect h i e y t tone.kind)
    (directed : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      J.depictsDirectedStance h i e t tone)
    (notOwn : ¬ J.acceptsOwnCause h e t) (remaining : J.takesOtherAloneAsRemainingCause h e t) :
    F.AffectiveOrientation A E D h e t tone.direction := by
  obtain ⟨i,x,rep,here,same,felt⟩ := F.III27 A E D P R V U K h g b e y o t tone.kind human actual hg own
    body affects unblocked similar neutral depicted
  have cause := J.b40MatchesResponseToRemainingCause h b i e x t tone (directed i rep here) same notOwn remaining
  have classified : F.Felt A E D h x t tone.direction := by cases tone <;> exact felt
  exact F.socialExternalAttribution A E D P R V U h e x e t tone.direction cause classified

theorem III40 (h g b e y : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : K.similarBodies b e) (neutral : K.neutralToward h e t)
    (depicted : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      K.depictsAffect h i e y t .sadness)
    (directed : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      J.depictsDirectedStance h i e t .unfavorable)
    (notOwn : ¬ J.acceptsOwnCause h e t) (remaining : J.takesOtherAloneAsRemainingCause h e t) :
    F.AffectiveOrientation A E D h e t .sadness :=
  F.respondingToDirectedStance A E D P R V U K J h g b e y o t .unfavorable human actual hg own body
    affects unblocked similar neutral depicted directed notOwn remaining

theorem III41 (h g b e y : F.M.Thing) (o : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (body : F.N.Body e)
    (affects : A.imagination.affectAt b e o t) (unblocked : ¬ A.imagination.blocksPresence h e t)
    (similar : K.similarBodies b e) (neutral : K.neutralToward h e t)
    (depicted : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      K.depictsAffect h i e y t .joy)
    (directed : ∀ i, F.N.occurrenceRepresentedBy i b o → A.imagination.presentsAsHere h e i t →
      J.depictsDirectedStance h i e t .favorable)
    (notOwn : ¬ J.acceptsOwnCause h e t) (remaining : J.takesOtherAloneAsRemainingCause h e t) :
    F.AffectiveOrientation A E D h e t .joy :=
  F.respondingToDirectedStance A E D P R V U K J h g b e y o t .favorable human actual hg own body
    affects unblocked similar neutral depicted directed notOwn remaining

/-- The two affects may have different causal routes. A premise of
global affectlessness is not imposed in these corollaries. -/
theorem III40c1 (h e : F.M.Thing) (t : F.M.Time)
    (previous : F.AffectiveOrientation A E D h e t .joy)
    (responds : F.AffectiveOrientation A E D h e t .sadness) :
    F.OpposedOnSameObject A E D h e t :=
  (F.III31Conflict A E D h e t).1 previous responds

theorem III41c (h e : F.M.Thing) (t : F.M.Time)
    (previous : F.AffectiveOrientation A E D h e t .sadness)
    (responds : F.AffectiveOrientation A E D h e t .joy) :
    F.OpposedOnSameObject A E D h e t :=
  (F.III31Conflict A E D h e t).2 previous responds

end EthicaClosed.ThroughIIIEmbodied
#print axioms EthicaClosed.ThroughIIIEmbodied.III38
#print axioms EthicaClosed.ThroughIIIEmbodied.III38AboveBaseline
#print axioms EthicaClosed.ThroughIIIEmbodied.III39
#print axioms EthicaClosed.ThroughIIIEmbodied.III40
#print axioms EthicaClosed.ThroughIIIEmbodied.III41
#print axioms EthicaClosed.ThroughIIIEmbodied.III40c1
#print axioms EthicaClosed.ThroughIIIEmbodied.III41c
