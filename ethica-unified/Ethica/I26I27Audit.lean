import Ethica.Pure.DeterminateOperations
import Ethica.I26I27
import Ethica.I16Model

namespace EthicaPartI.Audit

def operationWithoutDivineDetermination : EthicaPartI := { infiniteModes with
  determinesThis _ _ _ := False
}

def noDivineDeterminationCore : CoreModel := ⟨operationWithoutDivineDetermination,by
  have h := infiniteCore
  exact ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,h.a3,h.a4,h.a5,h.a6,h.a7⟩⟩

theorem i26DeterminerGapEvenWhenI25 :
    ∃ S : CoreModel.{0}, S.val.I25Statement ∧ ¬ S.val.I26Statement := by
  refine ⟨noDivineDeterminationCore,Extended.I25 infiniteExtended,?_⟩
  rintro ⟨_,_,all,_⟩
  exact all false (1 : Nat) () trivial trivial

def IsNotOperation : EthicaTarget Nat Unit → Prop
  | .operation _ _ => False
  | _ => True

def namedButNotOperative : EthicaPartI := { infiniteModes with
  attemptsToUndoDetermination _ _ _ := True
  operative _ c t := c = (0 : Nat) ∧ IsNotOperation t
  obtains _ t := IsNotOperation t
}

def notOperativeCore : CoreModel := ⟨namedButNotOperative,by
  have h := infiniteCore
  refine ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,?_,h.a4,h.a5,h.a6,h.a7⟩
  exact ⟨fun _ _ _ h => h.2.2,fun _ _ h t => h ⟨(0 : Nat),rfl,rfl,t⟩⟩⟩

theorem i27OperativityGapEvenWhenI26 :
    ∃ S : CoreModel.{0}, S.val.I26Statement ∧ ¬ S.val.I27Statement := by
  refine ⟨notOperativeCore,
    ⟨(0 : Nat),infiniteGod,fun _ _ _ _ h => h.elim,fun _ _ _ _ _ h => h.2.elim⟩,?_⟩
  intro all
  exact all (0 : Nat) false (1 : Nat) () infiniteGod trivial rfl ⟨trivial,id⟩

/-- I.27 is equivalent to the existence of some operative cause
    in the cases where an undo is actually attempted. It does not
    require the operative witness to be the named determiner. -/
theorem i27EquivalentToSomeCauseAtAttempt (S : CoreModel) :
    S.val.I27Statement ↔ ∀ g w x o, S.val.God g → S.val.isCase w →
      S.val.determinesThis g x o → S.val.attemptsToUndoDetermination w x o →
      ∃ c, S.val.Given w c (.operation x o) := by
  constructor
  · intro i27 g w x o god valid named attempt
    exact (EthicaPure.i27FailedAttemptIffOperativeCause S w x o attempt).mp
      (i27 g w x o god valid named)
  · intro coverage g w x o god valid named undone
    obtain ⟨c,given⟩ := coverage g w x o god valid named undone.1
    exact EthicaPure.i27CannotUndoWhileCauseIsGiven S w c x o given undone

def switchingCause (c : Nat) (t : EthicaTarget Nat Unit) : Prop :=
  c = 0 ∨ (c = 1 ∧ ¬ IsNotOperation t)

def switchingOperationCause : EthicaPartI := { infiniteModes with
  operative (w : Bool) (c : Nat) t := (IsNotOperation t ∧ c = 0) ∨
    (¬ IsNotOperation t ∧ if w = true then c = 1 else c = 0)
  causes := switchingCause
  dependsForKnowledge t c := switchingCause c t
  includesInKnowledge t c := switchingCause c t
  attemptsToUndoDetermination _ _ _ := True
}

def switchingOperationCore : CoreModel := ⟨switchingOperationCause,by
  have h := infiniteCore
  refine ⟨h.d1,h.d2Cross,h.d3,h.d5,h.a1,h.a2,?_,?_,h.a5,h.a6,h.a7⟩
  · refine ⟨fun _ _ _ _ => trivial,?_⟩
    intro w t none _
    apply none
    cases t with
    | operation x o =>
      cases w
      · exact ⟨(0 : Nat),.inl rfl,.inr ⟨id,rfl⟩⟩
      · exact ⟨(1 : Nat),.inr ⟨rfl,id⟩,.inr ⟨id,rfl⟩⟩
    | existence x => exact ⟨(0 : Nat),.inl rfl,.inl ⟨trivial,rfl⟩⟩
    | essence x => exact ⟨(0 : Nat),.inl rfl,.inl ⟨trivial,rfl⟩⟩
    | duration x => exact ⟨(0 : Nat),.inl rfl,.inl ⟨trivial,rfl⟩⟩
  · intro _ _ cause; exact ⟨cause,cause⟩⟩

/-- In two admissible cases the same attempt fails on the same
    operation. What changes is the operative cause, not I.26's
    named determiner. The stronger B85 implication fails. -/
theorem i27HoldsWithDifferentOperativeAgent :
    switchingOperationCause.I26Statement ∧ switchingOperationCause.I27Statement ∧
    switchingOperationCause.determinesThis (0 : Nat) (2 : Nat) () ∧
    switchingOperationCause.Given false (0 : Nat) (.operation (2 : Nat) ()) ∧
    switchingOperationCause.Given true (1 : Nat) (.operation (2 : Nat) ()) ∧
    ¬ switchingOperationCause.Given true (0 : Nat) (.operation (2 : Nat) ()) ∧
    switchingOperationCause.attemptsToUndoDetermination true (2 : Nat) () := by
  have first : ∀ w x o, switchingOperationCause.isCase w →
      switchingOperationCause.DeterminateIn w x o →
      switchingOperationCause.determinesThis (0 : Nat) x o := fun _ _ _ _ _ => rfl
  exact ⟨⟨(0 : Nat),infiniteGod,first,EthicaPure.i26SecondHalfFromFirst switchingOperationCore (0 : Nat) first⟩,
    fun _ _ _ _ _ _ _ undo => undo.2 trivial,rfl,⟨.inl rfl,.inr ⟨id,rfl⟩⟩,
    ⟨.inr ⟨rfl,id⟩,.inr ⟨id,rfl⟩⟩,
    fun got => got.2.elim And.left (fun bad => (by decide : (0 : Nat) ≠ 1) bad.2),trivial⟩

/-- For the operation-only part of I.29, I.26 and I.27 already
    transport the outcome in both directions if an undo is
    attempted at each destination. This does not prove existence
    invariance, nor the case where an attempt is unavailable. -/
theorem i29OperationInvariantWhenBothCasesAttempt (M : EthicaPartI)
    (i26 : M.I26Statement) (i27 : M.I27Statement)
    (w v : M.Case) (x : M.Thing) (o : M.Operation)
    (validW : M.isCase w) (validV : M.isCase v)
    (attemptW : M.attemptsToUndoDetermination w x o)
    (attemptV : M.attemptsToUndoDetermination v x o) :
    M.DeterminateIn w x o ↔ M.DeterminateIn v x o := by
  obtain ⟨g,god,determines,_⟩ := i26
  exact ⟨fun here => Classical.byContradiction (fun absent =>
    i27 g v x o god validV (determines w x o validW here) ⟨attemptV,absent⟩),
    fun there => Classical.byContradiction (fun absent =>
    i27 g w x o god validW (determines v x o validV there) ⟨attemptW,absent⟩)⟩

#print axioms i26DeterminerGapEvenWhenI25
#print axioms i27OperativityGapEvenWhenI26
end EthicaPartI.Audit
