import Ethica.PartIII.AffectiveAssociation

namespace EthicaPartIII
open EthicaPartII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}
variable {W : BodyMotion N} {Q : HumanBodyVocabulary W}
variable {J : ImaginationVocabulary Q} {E : AffectiveRecall J}

inductive TimeReference | past | present | future

structure TemporalAffectBridges (D : AssociatedPower E) where
  timeImage : M.Thing → M.Thing → M.Time → TimeReference → Prop
  inIsolation : M.Thing → M.Thing → M.Time → TimeReference → Prop
  bodilyImageType : M.Thing → M.Thing → M.Time → TimeReference → M.Thing
  affectForBodilyImageType : M.Thing → M.Thing → M.Time → M.Thing
  doubt : M.Thing → M.Thing → M.Time → Prop
  b18IsolatedTimeImageDoesNotChangeBodilyImageType :
    ∀ h e t (r : TimeReference), ImaginesAt Q J h e t → timeImage h e t r →
      inIsolation h e t r → bodilyImageType h e t r = bodilyImageType h e t .present

namespace TemporalAffectBridges
variable {D : AssociatedPower E} (V : TemporalAffectBridges D)

def affect (h e : M.Thing) (t : M.Time) (r : TimeReference) : M.Thing :=
  V.affectForBodilyImageType h (V.bodilyImageType h e t r) t

def Hope (h e : M.Thing) (t : M.Time) (r : TimeReference) : Prop :=
  r ≠ .present ∧ V.timeImage h e t r ∧ V.doubt h e t ∧ D.Benefit h (V.affect h e t r) t

def Fear (h e : M.Thing) (t : M.Time) (r : TimeReference) : Prop :=
  r ≠ .present ∧ V.timeImage h e t r ∧ V.doubt h e t ∧ D.Harm h (V.affect h e t r) t

def Security (h e : M.Thing) (t : M.Time) (r : TimeReference) : Prop :=
  r ≠ .present ∧ V.timeImage h e t r ∧ ¬ V.doubt h e t ∧ D.Benefit h (V.affect h e t r) t

def Despair (h e : M.Thing) (t : M.Time) (r : TimeReference) : Prop :=
  r ≠ .present ∧ V.timeImage h e t r ∧ ¬ V.doubt h e t ∧ D.Harm h (V.affect h e t r) t
end TemporalAffectBridges

namespace Extended
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {W : BodyMotion T.val.val} (Q : HumanBodyVocabulary W) (J : ImaginationVocabulary Q)
variable {E : AffectiveRecall J} {D : AssociatedPower E} (V : TemporalAffectBridges D)

theorem III18 (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
    (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
    (O : ObjectOccurrenceBridges T.val.val) (L : InteractionLaws W)
    (R : AffectionContent W) (K : ImaginationBridges Q J R)
    (h g b e : S.val.val.Thing) (hum : T.val.val.human h)
    (ah : S.val.val.Exists h) (hg : S.val.val.God g)
    (body : T.val.val.Body b) (other : T.val.val.Body e) (db : T.val.val.directMindObject h b)
    (j : S.val.val.Idea) (primary : T.val.val.primaryIdeaFor j h)
    (rj : S.val.val.ideatum j = .existence b) (hb : S.val.val.FiniteDeterminate b)
    (o : S.val.val.Operation) (t : S.val.val.Time) (r : TimeReference)
    (aff : J.affectAt b e o t) (openImage : ¬ J.blocksPresence h e t)
    (dated : V.timeImage h e t r) (alone : V.inIsolation h e t r) :
    (D.Benefit h (V.affect h e t r) t ↔ D.Benefit h (V.affect h e t .present) t) ∧
    (D.Harm h (V.affect h e t r) t ↔ D.Harm h (V.affect h e t .present) t) := by
  have img := EthicaPartII.Extended.II17 S T H B P F O W Q L R J K h g b e hum ah hg
    body other db j primary rj hb o t aff openImage
  unfold TemporalAffectBridges.affect
  rw [V.b18IsolatedTimeImageDoesNotChangeBodilyImageType h e t r img dated alone]
  exact ⟨Iff.rfl,Iff.rfl⟩
end Extended

structure PreservationImages (D : AssociatedPower E) where
  picturesPreserved : M.Thing → M.Thing → M.Thing → M.Time → Prop
  picturesDestroyed : M.Thing → M.Thing → M.Thing → M.Time → Prop
  favorsImage : M.Thing → M.Thing → M.Time → Prop
  favorsExclusion : M.Thing → M.Thing → M.Time → Prop
  helps : M.Thing → M.Thing → M.Time → Prop
  impedes : M.Thing → M.Thing → M.Time → Prop
  b19LovedImageIsFavored : ∀ h e t, D.Loves h e t → favorsImage h e t
  b20HatedImageIsExcluded : ∀ h e t, D.Hates h e t → favorsExclusion h e t
  b19PreservationHelps : ∀ h e x t, favorsImage h e t → picturesPreserved h e x t → helps h x t
  b19DestructionImpedes : ∀ h e x t, favorsImage h e t → picturesDestroyed h e x t → impedes h x t
  b20DestructionHelpsExclusion : ∀ h e x t, favorsExclusion h e t → picturesDestroyed h e x t → helps h x t
  helpfulImageIsPositive : ∀ h x t, helps h x t → D.Benefit h x t
  impedingImageIsNegative : ∀ h x t, impedes h x t → D.Harm h x t

namespace PreservationImages
variable {D : AssociatedPower E} (V : PreservationImages D)

theorem III19 (h e x : M.Thing) (t : M.Time) (love : D.Loves h e t) :
    (V.picturesDestroyed h e x t → D.Harm h x t) ∧
    (V.picturesPreserved h e x t → D.Benefit h x t) :=
  let favored := V.b19LovedImageIsFavored h e t love
  ⟨fun loss => V.impedingImageIsNegative h x t (V.b19DestructionImpedes h e x t favored loss),
   fun kept => V.helpfulImageIsPositive h x t (V.b19PreservationHelps h e x t favored kept)⟩

theorem III20 (h e x : M.Thing) (t : M.Time) (hate : D.Hates h e t)
    (loss : V.picturesDestroyed h e x t) : D.Benefit h x t :=
  V.helpfulImageIsPositive h x t (V.b20DestructionHelpsExclusion h e x t
    (V.b20HatedImageIsExcluded h e t hate) loss)
end PreservationImages

theorem sameCoreImageMayChangeWithUncertainty :
    ∃ core uncertain : Bool → Bool, ∃ strength : Bool → Nat,
      core false = core true ∧ uncertain false ≠ uncertain true ∧ strength true < strength false :=
  ⟨fun _ => true, id, fun b => if b then 0 else 1, rfl, by decide, by decide⟩
end EthicaPartIII
#print axioms EthicaPartIII.Extended.III18
#print axioms EthicaPartIII.PreservationImages.III19
#print axioms EthicaPartIII.PreservationImages.III20
