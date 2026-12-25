import Ethica.PartIII.Core

namespace EthicaPartIII
variable {M : EthicaPartI} {N : EthicaPartII.Vocabulary M}

/-- Origins of powers are explanatory, not additional individual bearers. -/
structure ConatusVocabulary (_ : Vocabulary N) where
  remainsWithin : M.Thing → M.Thing → Prop -- factor, bearer
  destroys : M.Thing → M.Thing → Prop -- destroying cause, thing destroyed
  definitionAffirmsNature : M.Thing → Prop
  cooccursInBearer : M.Thing → M.Thing → M.Thing → Prop
  opposes : M.Thing → M.Thing → Prop
  tendsToPersist : M.Thing → Prop
  effectOfActualEssence : M.Thing → M.Thing → Prop
  effectOfPersistence : M.Thing → M.Thing → Prop

namespace ConatusVocabulary

variable {A : Vocabulary N} (C : ConatusVocabulary A)

def Contraries (x y : M.Thing) : Prop := ¬ ∃ b, C.cooccursInBearer x y b
def SameOperativeProfile (x : M.Thing) : Prop :=
  ∀ y, C.effectOfActualEssence x y ↔ C.effectOfPersistence x y

structure ConatusBridges : Prop where
  b04DefinitionAffirms : ∀ x, M.Exists x → C.definitionAffirmsNature x
  b04AffirmationPrecludesInternalDestruction :
    ∀ x c, C.definitionAffirmsNature x → C.remainsWithin c x → ¬ C.destroys c x
  b05CooccurringDestroyerWouldDestroyFromWithin :
    ∀ x y b, C.destroys x y → C.cooccursInBearer x y b →
      M.Exists b ∧ C.remainsWithin x b ∧ C.destroys x b
  b06RepelsWhatWouldDestroy :
    ∀ x c, M.Exists x → C.destroys c x → ¬ C.remainsWithin c x → C.Contraries c x →
      C.opposes x c
  b06PowerInOppositionManifestsPersistence :
    ∀ g a x, M.God g → M.AttributeOf a g → M.expressesAttributeDeterminately x a →
      M.powerAspect g = M.essenceAspect g →
      (∀ c, C.destroys c x → C.opposes x c) → C.tendsToPersist x
  b07ActualEssenceIdentifiesEffectsOfThisNature :
    ∀ x y, M.Exists x → (C.effectOfActualEssence x y ↔ M.EffectFollowsFromNature x y)
  b07PowerWithThisDeterminateNatureHasSameEffect :
    ∀ x y, M.Exists x → C.tendsToPersist x →
      (∀ w v, M.isCase w → M.isCase v → M.sameDivineOrder w v →
        ∀ op, M.DeterminateIn w x op ↔ M.DeterminateIn v x op) →
      (M.EffectFollowsFromNature x y ↔ C.effectOfPersistence x y)

end ConatusVocabulary

open ConatusVocabulary
namespace Extended
variable {A : Vocabulary N}
variable (S : EthicaPartI.ExtendedModel) (T : EthicaPartII.ExtendedModel S)
variable {A : Vocabulary T.val.val} (C : ConatusVocabulary A) (B : ConatusVocabulary.ConatusBridges C)

include B

theorem III04 (x c : S.val.val.Thing) (actual : S.val.val.Exists x) (kill : C.destroys c x) :
    ¬ C.remainsWithin c x :=
  fun inc => B.b04AffirmationPrecludesInternalDestruction x c (B.b04DefinitionAffirms x actual) inc kill

theorem III05 (x y : S.val.val.Thing) (kill : C.destroys x y) : C.Contraries x y := by
  rintro ⟨b,co⟩
  obtain ⟨existsB,inner,destr⟩ := B.b05CooccurringDestroyerWouldDestroyFromWithin x y b kill co
  exact III04 S T C B b x existsB destr inner

theorem III06 (x : S.val.val.Thing) (actual : S.val.val.Exists x)
    (nongod : ∀ g, S.val.val.God g → x ≠ g) : C.tendsToPersist x := by
  obtain ⟨g,hg,kind⟩ := EthicaPartI.Extended.I25c S
  obtain ⟨_,a,attr,_,determ⟩ := kind x actual (nongod g hg)
  exact B.b06PowerInOppositionManifestsPersistence g a x hg attr determ
    (EthicaPartI.Extended.I34 S g hg)
    (fun c stop => B.b06RepelsWhatWouldDestroy x c actual stop
      (III04 S T C B x c actual stop) (III05 S T C B c x stop))

/-- Verified as equality of effect profiles on the same individual.
    This is not numerical identity of independently defined capacities. -/
theorem III07 (x : S.val.val.Thing) (actual : S.val.val.Exists x)
    (nongod : ∀ g, S.val.val.God g → x ≠ g) :
    C.SameOperativeProfile x ∧ ∃ y, C.effectOfActualEssence x y ∧ C.effectOfPersistence x y := by
  have effort := III06 S T C B x actual nongod
  obtain ⟨_,_,invariant⟩ := EthicaPartI.Extended.I29 S
  have invariance w v hw hv ord op := ((invariant x actual w v hw hv ord).2 op).1
  have same (y : S.val.val.Thing) :=
    (B.b07ActualEssenceIdentifiesEffectsOfThisNature x y actual).trans
      (B.b07PowerWithThisDeterminateNatureHasSameEffect x y actual effort invariance)
  obtain ⟨y,effect⟩ := EthicaPartI.Extended.I36 S x actual
  have ee := (B.b07ActualEssenceIdentifiesEffectsOfThisNature x y actual).mpr effect
  exact ⟨same,y,ee,(same y).mp ee⟩

end Extended

/-- Non-self-destruction alone does not entail an active tendency to persist. -/
theorem noInnerDestroyerWithoutPositiveEffort :
    ∃ internal destroys : Bool → Prop, ∃ tends : Prop,
      (∀ c, internal c → ¬ destroys c) ∧ ¬ tends :=
  ⟨fun b => b = false,fun b => b = true,False,by intro b h d; exact Bool.noConfusion (h.symm.trans d),id⟩

/-- A shared witness of efficacy does not establish equality of effects. -/
theorem someCommonEffectDoesNotIdentifyEffectProfiles :
    ∃ essence effort : Bool → Prop, essence false ∧ effort false ∧ ¬ (∀ s, essence s ↔ effort s) :=
  ⟨fun _ => True,fun s => s = false,trivial,rfl,fun h => Bool.noConfusion ((h true).mp trivial)⟩

end EthicaPartIII

#print axioms EthicaPartIII.Extended.III04
#print axioms EthicaPartIII.Extended.III05
#print axioms EthicaPartIII.Extended.III06
#print axioms EthicaPartIII.Extended.III07
