import Ethica.PartV.AffectUnderstanding

namespace EthicaOriginalLocal

def localV02Joy (_ : Bool) : Prop := True
def localV02Sorrow (_ : Bool) : Prop := False
def localV02OldCauseThought (t : Bool) : Prop := t = false
def localV02OtherThought (t : Bool) : Prop := t = true
def localV02Love (t : Bool) : Prop := localV02Joy t ∧ localV02OldCauseThought t
def localV02Hate (t : Bool) : Prop := localV02Sorrow t ∧ localV02OldCauseThought t

/-- This is the persistence of one wavering episode, not a second
episode of love toward the removed external cause. -/
def localV02Wavering (t : Bool) : Prop := t = true
def localV02OriginatesFromLove (t : Bool) : Prop :=
  t = true ∧ localV02Love false

theorem v02DefinitionRoutesAreLocallyValid
    (joy sorrow external : Bool → Prop) (t : Bool) (detach : ¬ external t) :
    ¬ (joy t ∧ external t) ∧ ¬ (sorrow t ∧ external t) :=
  ⟨fun h => detach h.2,fun h => detach h.2⟩

/-- The historical interpretation of 'arising from'. The exact form
definitions eliminate the love and hate directed toward that source;
they do not eliminate a still-occurring sequel without a premise of
ongoing dependence. -/
theorem v02RemovingLoveFormNeedNotRemoveEarlierWavering :
    (∀ t, localV02Love t ↔ localV02Joy t ∧ localV02OldCauseThought t) ∧
    (∀ t, localV02Hate t ↔ localV02Sorrow t ∧ localV02OldCauseThought t) ∧
    localV02Love false ∧ localV02Joy true ∧ localV02OtherThought true ∧
    ¬ localV02OldCauseThought true ∧ ¬ localV02Love true ∧ ¬ localV02Hate true ∧
    localV02OriginatesFromLove true ∧ localV02Wavering true := by
  have removed : ¬ localV02OldCauseThought true := Bool.noConfusion
  have forms := v02DefinitionRoutesAreLocallyValid localV02Joy localV02Sorrow
    localV02OldCauseThought true removed
  exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,⟨trivial,rfl⟩,trivial,rfl,removed,forms.1,forms.2,
    ⟨rfl,trivial,rfl⟩,rfl⟩

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.v02RemovingLoveFormNeedNotRemoveEarlierWavering
