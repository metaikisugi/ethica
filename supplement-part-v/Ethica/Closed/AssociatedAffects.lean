import Ethica.Closed.EmbodiedEffort
import Ethica.PartIII.AffectiveAssociation

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied)
variable (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination)

/-- Classes of changes attributable to one affect, not the net
change of the entire mind during that interval. -/
inductive Direction | neutral | joy | sadness

structure AffectAttribution where
  contribution : F.M.Thing → F.M.Thing → F.M.Time → Direction
  elicited : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  equalForce : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b15Accidental :
    ∀ h b e d x y u t o p,
      A.imagination.affectAt b e o u → A.imagination.affectAt b d p u →
      E.cue e x → E.cue d y → A.imagination.remembersAt h d t →
      E.efficientSource e x → contribution h x t = .neutral →
      E.experienced h x t → E.experienced h y t →
      ¬ E.efficientSource e y → elicited h e y t
  b15IdeaAccompanies :
    ∀ h e y t, elicited h e y t → E.attributesExternally h e y t
  b16FeatureActivation :
    ∀ h e z f y t, elicited h e y t → E.cue e f → E.cue z f →
      ImaginesAt A.humanBody A.imagination h z t → E.experienced h y t ∧ elicited h z y t
  b17DirectCauseAppearsAsSuch :
    ∀ h z y t, ImaginesAt A.humanBody A.imagination h z t →
      E.experienced h y t → E.efficientSource z y → E.attributesExternally h z y t

variable (D : AffectAttribution F A E)

def Felt (h y : F.M.Thing) (t : F.M.Time) (k : Direction) : Prop :=
  E.experienced h y t ∧ D.contribution h y t = k

def AffectiveOrientation (h z : F.M.Thing) (t : F.M.Time) (k : Direction) : Prop :=
  ∃ y, F.Felt A E D h y t k ∧ E.attributesExternally h z y t

/-- One dating witness serves both original bodily effects.
Recalled object and recovered affect are separate claims. -/
theorem III14 (As : AssociationBridges A.humanBody A.imagination)
    (h g b e d x y : F.M.Thing) (u t : F.M.Time) (o p : F.M.Operation)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (bd : F.N.Body d) (different : d ≠ e)
    (ordered : F.N.timeNoLater u t)
    (le : A.imagination.affectAt b e o u) (ri : A.imagination.affectAt b d p u)
    (cx : E.cue e x) (cy : E.cue d y)
    (hx : E.experienced h x u) (hy : E.experienced h y u)
    (current : E.experienced h x t) (replay : A.imagination.returnedFromTrace b e t)
    (allowed : ¬ A.imagination.blocksPresence h d t) :
    A.imagination.remembersAt h d t ∧ E.experienced h y t := by
  have recalls := F.C.II18 A As h g b e human actual hg own t replay d bd different
    ⟨u,o,p,le,ri⟩ allowed
  exact ⟨recalls,E.b14RecallOfCueReinstatesAffect h b e d x y u t o p ordered le ri cx cy hx hy current recalls⟩

theorem III15 (As : AssociationBridges A.humanBody A.imagination)
    (h g b e d x y : F.M.Thing) (u t : F.M.Time) (o p : F.M.Operation)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (bd : F.N.Body d) (different : d ≠ e)
    (ordered : F.N.timeNoLater u t)
    (le : A.imagination.affectAt b e o u) (ri : A.imagination.affectAt b d p u)
    (cx : E.cue e x) (cy : E.cue d y)
    (hx : E.experienced h x u) (hy : E.experienced h y u)
    (current : E.experienced h x t) (replay : A.imagination.returnedFromTrace b e t)
    (allowed : ¬ A.imagination.blocksPresence h d t)
    (source : E.efficientSource e x) (neutral : D.contribution h x t = .neutral)
    (indirect : ¬ E.efficientSource e y) :
    E.experienced h y t ∧ D.elicited h e y t ∧ ¬ E.efficientSource e y := by
  obtain ⟨recalled,feels⟩ := F.III14 A E As h g b e d x y u t o p human actual hg own bd different
    ordered le ri cx cy hx hy current replay allowed
  exact ⟨feels,D.b15Accidental h b e d x y u t o p le ri cx cy recalled source neutral current feels indirect,indirect⟩

/-- The very same revived joy or sadness enters its attribution. The
subject's attribution does not make the object an efficient cause. -/
theorem III15c (h z y : F.M.Thing) (t : F.M.Time) (k : Direction)
    (felt : F.Felt A E D h y t k) (elicited : D.elicited h z y t) :
    F.AffectiveOrientation A E D h z t k :=
  ⟨y,felt,D.b15IdeaAccompanies h z y t elicited⟩

theorem III16 (h e z f y : F.M.Thing) (t : F.M.Time) (k : Direction)
    (association : D.elicited h e y t) (featureAtSource : E.cue e f)
    (featureAtTarget : E.cue z f) (image : ImaginesAt A.humanBody A.imagination h z t)
    (classified : D.contribution h y t = k) (featureNotCause : ¬ E.efficientSource f y) :
    F.AffectiveOrientation A E D h z t k ∧ ¬ E.efficientSource f y := by
  obtain ⟨felt,activation⟩ := D.b16FeatureActivation h e z f y t association featureAtSource featureAtTarget image
  exact ⟨F.III15c A E D h z y t k ⟨felt,classified⟩ activation,featureNotCause⟩

theorem III17 (h e z f good bad : F.M.Thing) (t : F.M.Time)
    (association : D.elicited h e good t) (featureAtSource : E.cue e f)
    (featureAtTarget : E.cue z f) (image : ImaginesAt A.humanBody A.imagination h z t)
    (positive : D.contribution h good t = .joy) (featureNotCause : ¬ E.efficientSource f good)
    (negative : F.Felt A E D h bad t .sadness) (source : E.efficientSource z bad)
    (equalForce : D.equalForce h good bad t) :
    F.AffectiveOrientation A E D h z t .joy ∧ F.AffectiveOrientation A E D h z t .sadness ∧
      good ≠ bad ∧ D.equalForce h good bad t := by
  have love := (F.III16 A E D h e z f good t .joy association featureAtSource featureAtTarget image positive featureNotCause).1
  have hate : F.AffectiveOrientation A E D h z t .sadness :=
    ⟨bad,negative,D.b17DirectCauseAppearsAsSuch h z bad t image negative.1 source⟩
  refine ⟨love,hate,?_,equalForce⟩
  intro eq
  exact Direction.noConfusion (positive.symm.trans (eq.symm ▸ negative.2))

end EthicaClosed.ThroughIIIEmbodied

#print axioms EthicaClosed.ThroughIIIEmbodied.III14
#print axioms EthicaClosed.ThroughIIIEmbodied.III15
#print axioms EthicaClosed.ThroughIIIEmbodied.III15c
#print axioms EthicaClosed.ThroughIIIEmbodied.III16
#print axioms EthicaClosed.ThroughIIIEmbodied.III17
