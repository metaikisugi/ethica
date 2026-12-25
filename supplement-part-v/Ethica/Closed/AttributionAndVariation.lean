import Ethica.Closed.TransferredAffects
import Ethica.PartIII.Variation

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII EthicaPartIII
variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : AffectiveRecall A.imagination) (D : AffectAttribution F A E)

def DirectedThroughResponse (h e x : F.M.Thing) (t : F.M.Time) (k : Direction) : Prop :=
  F.Felt A E D h x t k ∧ E.attributesExternally h e x t

theorem III48 (h e x : F.M.Thing) (t : F.M.Time) (k : Direction)
    (detached : ¬ E.attributesExternally h e x t) :
    ¬ F.DirectedThroughResponse A E D h e x t k :=
  fun witnessed => detached witnessed.2

theorem III48AllRoutes (h e : F.M.Thing) (t : F.M.Time) (k : Direction)
    (detached : ∀ x, ¬ E.attributesExternally h e x t) :
    ¬ F.AffectiveOrientation A E D h e t k :=
  fun ⟨x,withK,ascribed⟩ => F.III48 A E D h e x t k (detached x) ⟨withK,ascribed⟩

structure AttributionOrder (Degree : Type) [LT Degree] where
  charge : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Degree
  toward : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Degree → Degree
  b48LowerChargeLowersTargetAffect :
    ∀ h e x t low high, low < high → toward h e x t low < toward h e x t high

theorem III48Partial {Degree : Type} [LT Degree] (T : AttributionOrder F Degree)
    (h e x : F.M.Thing) (t : F.M.Time) (k : Direction) (low : Degree)
    (felt : F.Felt A E D h x t k) (less : low < T.charge h e x t) :
    F.Felt A E D h x t k ∧ T.toward h e x t low < T.toward h e x t (T.charge h e x t) :=
  ⟨felt,T.b48LowerChargeLowersTargetAffect h e x t _ _ less⟩

structure ImaginedCausation (Degree : Type) [LT Degree] (T : AttributionOrder F Degree) where
  imaginedFree : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  imaginedDetermined : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  determinedCharge : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Degree
  b49OtherCausesDiminishCharge :
    ∀ h e x t, imaginedFree h e x t → imaginedDetermined h e x t →
      determinedCharge h e x t < T.charge h e x t

theorem III49 {Degree : Type} [LT Degree] (T : AttributionOrder F Degree)
    (I : ImaginedCausation F Degree T) (h e x : F.M.Thing) (t : F.M.Time) (k : Direction)
    (felt : F.Felt A E D h x t k) (asFree : I.imaginedFree h e x t)
    (asDetermined : I.imaginedDetermined h e x t) :
    T.toward h e x t (I.determinedCharge h e x t) < T.toward h e x t (T.charge h e x t) :=
  (F.III48Partial A E D T h e x t k _ felt (I.b49OtherCausesDiminishCharge h e x t asFree asDetermined)).2

structure DatedDoubt (T : TemporalImageCore F A) where
  doubtfulOutcome : F.M.Thing → F.M.Idea → F.M.Time → Prop
  unstable : F.M.Thing → F.M.Thing → F.M.Time → Prop

def IsHopeOrFear (T : TemporalImageCore F A) (S : DatedDoubt F A T)
    (h x : F.M.Thing) (i : F.M.Idea) (t : F.M.Time) (r : TimeReference) (k : Direction) : Prop :=
  (k = .joy ∨ k = .sadness) ∧ F.Felt A E D h x t k ∧ r ≠ .present ∧ T.dated h i t r ∧
    S.doubtfulOutcome h i t ∧ S.unstable h x t

theorem III50 (As : AssociationBridges A.humanBody A.imagination)
    (T : TemporalImageCore F A) (S : DatedDoubt F A T)
    (h g b e d x y : F.M.Thing) (i : F.M.Idea) (u t : F.M.Time) (o p : F.M.Operation)
    (r : TimeReference) (k : Direction)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (bd : F.N.Body d) (different : d ≠ e)
    (ordered : F.N.timeNoLater u t)
    (le : A.imagination.affectAt b e o u) (ri : A.imagination.affectAt b d p u)
    (cx : E.cue e x) (dy : E.cue d y)
    (thenX : E.experienced h x u) (thenY : E.experienced h y u)
    (nowX : E.experienced h x t) (replay : A.imagination.returnedFromTrace b e t)
    (unblocked : ¬ A.imagination.blocksPresence h d t)
    (source : E.efficientSource e x) (neutral : D.contribution h x t = .neutral)
    (indirect : ¬ E.efficientSource e y)
    (classification : D.contribution h y t = k) (joyOrSad : k = .joy ∨ k = .sadness)
    (notPresent : r ≠ .present) (date : T.dated h i t r)
    (doubt : S.doubtfulOutcome h i t) (unstable : S.unstable h y t)
    (sameAffect : T.affectOf h (T.bodilyAspect i r) t = y) :
    F.IsHopeOrFear A E D T S h y i t r k ∧ D.elicited h e y t ∧ ¬ E.efficientSource e y ∧
      T.affectOf h (T.bodilyAspect i r) t = y := by
  obtain ⟨felt,elicited,no⟩ := F.III15 A E D As h g b e d x y u t o p human actual hg own bd
    different ordered le ri cx dy thenX thenY nowX replay unblocked source neutral indirect
  exact ⟨⟨joyOrSad,⟨felt,classification⟩,notPresent,date,doubt,unstable⟩,elicited,no,sameAffect⟩


/-- Use the same actual bodily association for III.36 and III.50.
The time, doubt and instability must concern the very affect
recovered through that association, rather than another token. -/
theorem III50FromRecurrence (As : AssociationBridges A.humanBody A.imagination)
    (T : TemporalImageCore F A) (S : DatedDoubt F A T)
    (h g b e d : F.M.Thing) (i : F.M.Idea) (t : F.M.Time) (r : TimeReference) (k : Direction)
    (human : F.N.human h) (actual : F.M.Exists h) (hg : F.M.God g)
    (own : F.N.directMindObject h b) (s : RecurrenceOfCircumstance F A E D h b e d t)
    (classified : D.contribution h s.targetResponse t = k) (joyOrSad : k = .joy ∨ k = .sadness)
    (notPresent : r ≠ .present) (date : T.dated h i t r)
    (doubt : S.doubtfulOutcome h i t) (unstable : S.unstable h s.targetResponse t)
    (sameAffect : T.affectOf h (T.bodilyAspect i r) t = s.targetResponse) :
    F.IsHopeOrFear A E D T S h s.targetResponse i t r k ∧
      D.elicited h e s.targetResponse t ∧ ¬ E.efficientSource e s.targetResponse ∧
      T.affectOf h (T.bodilyAspect i r) t = s.targetResponse :=
  F.III50 A E D As T S h g b e d s.cueResponse s.targetResponse i s.u t s.first s.second r k
    human actual hg own s.body s.different s.ordered s.left s.right s.cx s.cy s.hx s.hy
    s.current s.replay s.allowed s.source s.neutral s.indirect classified joyOrSad
    notPresent date doubt unstable sameAffect

structure BodilyEncounter (h e : F.M.Thing) (t : F.M.Time) where
  body : F.M.Thing
  operation : F.M.Operation
  own : F.N.directMindObject h body
  affects : A.imagination.affectAt body e operation t
  unblocked : ¬ A.imagination.blocksPresence h e t

structure StateSensitiveAffect where
  influenceKind : F.M.Idea → F.M.Thing → F.M.Time → Direction → Prop
  bodilyContrast : F.M.Thing → F.M.Operation → F.M.Time → F.M.Thing → F.M.Operation → F.M.Time → Prop
  b51ContrastRecognizedInAffect :
    ∀ h j e t u (a : BodilyEncounter F A h e t) (b : BodilyEncounter F A j e u) i k,
      bodilyContrast a.body a.operation t b.body b.operation u →
      F.N.occurrenceRepresentedBy i a.body a.operation → A.imagination.presentsAsHere h e i t →
      F.N.occurrenceRepresentedBy k b.body b.operation → A.imagination.presentsAsHere j e k u →
      ∃ v w, influenceKind i h t v ∧ influenceKind k j u w ∧ v ≠ w

theorem III51 (T : StateSensitiveAffect F A) (h j g e : F.M.Thing) (t u : F.M.Time)
    (humanH : F.N.human h) (actualH : F.M.Exists h)
    (humanJ : F.N.human j) (actualJ : F.M.Exists j) (god : F.M.God g) (external : F.N.Body e)
    (a : BodilyEncounter F A h e t) (b : BodilyEncounter F A j e u)
    (contrast : T.bodilyContrast a.body a.operation t b.body b.operation u) :
    ∃ i k v w, A.imagination.presentsAsHere h e i t ∧ A.imagination.presentsAsHere j e k u ∧
      T.influenceKind i h t v ∧ T.influenceKind k j u w ∧ v ≠ w := by
  obtain ⟨i,ri,_,_,hi⟩ := F.C.II17 A h g a.body e humanH actualH god a.own external a.operation t a.affects a.unblocked
  obtain ⟨k,rk,_,_,hk⟩ := F.C.II17 A j g b.body e humanJ actualJ god b.own external b.operation u b.affects b.unblocked
  obtain ⟨v,w,kv,kw,ne⟩ := T.b51ContrastRecognizedInAffect h j e t u a b i k contrast ri hi rk hk
  exact ⟨i,k,v,w,hi,hk,kv,kw,ne⟩


/-- One witness pair compares people at the same time; the other
compares one person's encounters with that same object over time. -/
theorem III51Both (T : StateSensitiveAffect F A) (h j g e : F.M.Thing) (t u : F.M.Time)
    (humanH : F.N.human h) (actualH : F.M.Exists h)
    (humanJ : F.N.human j) (actualJ : F.M.Exists j) (god : F.M.God g) (external : F.N.Body e)
    (differentPeople : h ≠ j) (differentTimes : t ≠ u)
    (a : BodilyEncounter F A h e t) (b : BodilyEncounter F A j e t)
    (later : BodilyEncounter F A h e u)
    (cross : T.bodilyContrast a.body a.operation t b.body b.operation t)
    (within : T.bodilyContrast a.body a.operation t later.body later.operation u) :
    (h ≠ j ∧ ∃ i k v w, A.imagination.presentsAsHere h e i t ∧ A.imagination.presentsAsHere j e k t ∧
      T.influenceKind i h t v ∧ T.influenceKind k j t w ∧ v ≠ w) ∧
    (t ≠ u ∧ ∃ i k v w, A.imagination.presentsAsHere h e i t ∧ A.imagination.presentsAsHere h e k u ∧
      T.influenceKind i h t v ∧ T.influenceKind k h u w ∧ v ≠ w) :=
  ⟨⟨differentPeople,F.III51 A T h j g e t t humanH actualH humanJ actualJ god external a b cross⟩,
   ⟨differentTimes,F.III51 A T h h g e t u humanH actualH humanH actualH god external a later within⟩⟩

structure AttentionComparison (Span : Type) [LT Span] where
  span : F.M.Thing → F.M.Thing → F.M.Time → Span
  imaginesUniqueFeature : F.M.Thing → F.M.Thing → F.M.Time → Prop
  switchesFrom : F.M.Thing → F.M.Thing → F.M.Thing → F.M.Time → Prop
  b52RecallCanDisplaceAttention :
    ∀ h e d t, d ≠ e → A.imagination.remembersAt h d t → switchesFrom h e d t
  b52SwitchShortensComparedWithSingularImage :
    ∀ h e d z t, switchesFrom h e d t → imaginesUniqueFeature h z t → span h e t < span h z t

theorem III52 {Span : Type} [LT Span] (T : AttentionComparison F A Span)
    (As : AssociationBridges A.humanBody A.imagination) (h g b e d z : F.M.Thing)
    (t : F.M.Time) (human : F.N.human h) (actual : F.M.Exists h) (god : F.M.God g)
    (own : F.N.directMindObject h b) (replay : A.imagination.returnedFromTrace b e t)
    (body : F.N.Body d) (different : d ≠ e)
    (learned : LearnedTogether A.humanBody A.imagination b e d)
    (unblocked : ¬ A.imagination.blocksPresence h d t)
    (unique : T.imaginesUniqueFeature h z t) :
    A.imagination.remembersAt h d t ∧ T.span h e t < T.span h z t := by
  have recall := F.C.II18 A As h g b e human actual god own t replay d body different learned unblocked
  exact ⟨recall,T.b52SwitchShortensComparedWithSingularImage h e d z t
    (T.b52RecallCanDisplaceAttention h e d t different recall) unique⟩

end EthicaClosed.ThroughIIIEmbodied
#print axioms EthicaClosed.ThroughIIIEmbodied.III48
#print axioms EthicaClosed.ThroughIIIEmbodied.III48AllRoutes
#print axioms EthicaClosed.ThroughIIIEmbodied.III48Partial
#print axioms EthicaClosed.ThroughIIIEmbodied.III49
#print axioms EthicaClosed.ThroughIIIEmbodied.III50
#print axioms EthicaClosed.ThroughIIIEmbodied.III51
#print axioms EthicaClosed.ThroughIIIEmbodied.III52
#print axioms EthicaClosed.ThroughIIIEmbodied.III51Both

#print axioms EthicaClosed.ThroughIIIEmbodied.III50FromRecurrence
