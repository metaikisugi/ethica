import Ethica.Closed.AttributionAndVariation
import Ethica.PartIII.ReflectionAffects

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)

structure ContemplationOfPower (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge) where
  attendsToOwnPower : F.M.Thing → F.M.Operation → F.M.Time → Prop
  fromContemplation : F.M.Thing → F.M.Operation → F.M.Thing → F.M.Time → Prop
  clearer : F.M.Operation → F.M.Operation → Prop
  strongerJoy : F.M.Thing → F.M.Thing → Prop
  b53RecognitionOfPowerIsAffirming :
    ∀ h o t, S.knowsSelf h → attendsToOwnPower h o t →
      ∃ x, fromContemplation h o x t ∧ F.Felt A E D h x t .joy
  b53ClarityPreservesOrderOfJoy :
    ∀ h o p x y t, clearer p o → fromContemplation h o x t → fromContemplation h p y t →
      F.Felt A E D h x t .joy → F.Felt A E D h y t .joy → strongerJoy y x

theorem III53AcrossContributors (M : ThroughIIConstitution.ReflectionLayer F.C)
    (B : MetaperceptionBridges F.N M.links)
    (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
    (G : ContemplationOfPower F A E D S)
    (h g b e d : F.M.Thing) (o p : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (attentionO : G.attendsToOwnPower h o t) (attentionP : G.attendsToOwnPower h p t)
    (jointO : A.motion.jointlyDeterminesEffect b e o) (occO : F.N.objectOccurrence b o)
    (jointP : A.motion.jointlyDeterminesEffect b d p) (occP : F.N.objectOccurrence b p)
    (more : G.clearer p o) :
    ∃ x y, G.fromContemplation h o x t ∧ G.fromContemplation h p y t ∧
      F.Felt A E D h x t .joy ∧ F.Felt A E D h y t .joy ∧ G.strongerJoy y x := by
  obtain ⟨b₀,declared,_,_,through⟩ := F.C.II23 A M B S h g human actual hg
  obtain ⟨w,_,_,_,_,_,_,only,_⟩ := F.C.II13 h g human actual hg
  have eq := (only b₀ declared).trans (only b own).symm
  subst b₀
  obtain ⟨x,fromO,joyO⟩ := G.b53RecognitionOfPowerIsAffirming h o t (through e o jointO occO) attentionO
  obtain ⟨y,fromP,joyP⟩ := G.b53RecognitionOfPowerIsAffirming h p t (through d p jointP occP) attentionP
  exact ⟨x,y,fromO,fromP,joyO,joyP,G.b53ClarityPreservesOrderOfJoy h o p x y t more fromO fromP joyO joyP⟩

theorem III53 (M : ThroughIIConstitution.ReflectionLayer F.C)
    (B : MetaperceptionBridges F.N M.links)
    (S : SelfKnowledge F.N A.humanBody A.content A.imagination A.ownBodyKnowledge)
    (G : ContemplationOfPower F A E D S)
    (h g b e : F.M.Thing) (o p : F.M.Operation) (t : F.M.Time)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b)
    (attentionO : G.attendsToOwnPower h o t) (attentionP : G.attendsToOwnPower h p t)
    (jointO : A.motion.jointlyDeterminesEffect b e o) (occO : F.N.objectOccurrence b o)
    (jointP : A.motion.jointlyDeterminesEffect b e p) (occP : F.N.objectOccurrence b p)
    (more : G.clearer p o) :
    ∃ x y, G.fromContemplation h o x t ∧ G.fromContemplation h p y t ∧
      F.Felt A E D h x t .joy ∧ F.Felt A E D h y t .joy ∧ G.strongerJoy y x :=
  F.III53AcrossContributors A E D M B S G h g b e e o p t human actual hg own
    attentionO attentionP jointO occO jointP occP more

structure SelectiveEffort where
  triesQuaOwnNature : F.M.Thing → F.M.Thing → F.M.Time → Prop
  affirmsOwnPower : F.M.Thing → F.M.Thing → F.M.Time → Prop
  imagesImpotence : F.M.Thing → F.M.Thing → F.M.Time → Prop
  blocksOwnEffort : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b54ProfileAffirmsOwnPower :
    ∀ h x t, F.conatus.SameOperativeProfile h → triesQuaOwnNature h x t → affirmsOwnPower h x t
  b55ImpotenceOccursAsThwartedEffort :
    ∀ h y t, imagesImpotence h y t →
      ∃ x, triesQuaOwnNature h x t ∧ blocksOwnEffort h x y t
  b55ThwartingOfAffirmativeEffortIsSadness :
    ∀ h x y t, affirmsOwnPower h x t → blocksOwnEffort h x y t → F.Felt A E D h y t .sadness

theorem III54 (T : SelectiveEffort F A E D)
    (h x : F.M.Thing) (t : F.M.Time) (finite : F.M.FiniteDeterminate h)
    (tries : T.triesQuaOwnNature h x t) : T.affirmsOwnPower h x t :=
  T.b54ProfileAffirmsOwnPower h x t (F.persistence.III07 h finite).1 tries

theorem III55 (T : SelectiveEffort F A E D)
    (h y : F.M.Thing) (t : F.M.Time) (finite : F.M.FiniteDeterminate h)
    (impotence : T.imagesImpotence h y t) :
    ∃ x, T.triesQuaOwnNature h x t ∧ T.affirmsOwnPower h x t ∧
      T.blocksOwnEffort h x y t ∧ F.Felt A E D h y t .sadness := by
  obtain ⟨x,tries,blocked⟩ := T.b55ImpotenceOccursAsThwartedEffort h y t impotence
  have affirms := F.III54 A E D T h x t finite tries
  exact ⟨x,tries,affirms,blocked,T.b55ThwartingOfAffirmativeEffortIsSadness h x y t affirms blocked⟩

end EthicaClosed.ThroughIIIEmbodied
#print axioms EthicaClosed.ThroughIIIEmbodied.III53
#print axioms EthicaClosed.ThroughIIIEmbodied.III54
#print axioms EthicaClosed.ThroughIIIEmbodied.III55
