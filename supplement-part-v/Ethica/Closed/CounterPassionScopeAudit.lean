import Ethica.Closed.CounterPassion

namespace EthicaClosed.ThroughIIIAgency
open EthicaPartII

variable (F : ThroughIIIAgency) (K : F.ConstitutionalContext)
    (A : (F.atConstitution K).AffectionLayer)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) (B : PassionStrengthLaws F K A V P L)
    (D : CounterPassionLaws F K A V P L B)

/-- Actual-case physical realization of the *same* intervention in
IV.7. A form of bodily state and a represented occurrence alone do not
identify an actual extended modification or its concrete cause. The
field does not assert comparison of affects or exclusive explanation. -/
structure ActualCounterStateTrace (g : F.M.Thing) : Prop where
  extendsActualChange :
    ∀ h b o y, D.counterBodilyState F.M.actualCase h b o y →
      ∃ c a, F.M.Exists y ∧ F.M.Mode y ∧ F.M.AttributeOf a g ∧
        F.N.extendsAttribute a ∧ F.M.ofAttribute y a ∧
        F.M.Exists c ∧ F.M.Mode c ∧ F.M.ofAttribute c a ∧
        F.M.causes c (.existence y)

/-- IV.7's actual intervention and its representation are retained.
II.6 classifies the formal source of the very extended modification
opposed to the previous one, not merely the body that bears it.
The particular physical cause is supplied by ActualCounterStateTrace;
II.6 does not produce that finite cause. -/
theorem IV07WithActualCounterStateCause
    (h e g : F.M.Thing) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g)
    (atCase : B.inCase F.M.actualCase h e) (passive : F.layer.affect.Suffers h e)
    (change : D.checked F.M.actualCase h e ∨ D.removed F.M.actualCase h e)
    (W : ActualCounterStateTrace F K A V P L B D g) :
    ∃ b x y o i z c a, F.N.directMindObject h b ∧
      D.originalBodilyState F.M.actualCase h e x ∧
      D.counterBodilyState F.M.actualCase h b o y ∧
      F.N.occurrenceRepresentedBy i b o ∧ F.N.perceivesOccurrenceIdea h i ∧
      D.bodilyOpposite F.M.actualCase y x ∧ D.bodilyStronger F.M.actualCase y x ∧
      D.fromBodilyIdea F.M.actualCase h i z ∧
      D.affectOpposite F.M.actualCase h z e ∧ D.affectStronger F.M.actualCase h z e ∧
      F.M.Exists c ∧ F.M.causes c (.existence y) ∧ F.N.extendsAttribute a ∧
      F.N.formalCauseAsAttribute g a (.existence y) ∧
      F.N.formalCauseAsAttribute g a (.existence c) ∧
      ∀ d, d ≠ a → ¬ F.N.formalCauseAsAttribute g d (.existence y) := by
  obtain ⟨b,x,y,o,i,z,direct,orig,counter,rep,seen,opp,more,fromIdea,opposed,stronger⟩ :=
    F.IV07 K A V P L B D F.M.actualCase h e g human finite god atCase passive change
  obtain ⟨c,a,yexists,ymode,ga,extension,ya,cexists,cmode,ca,cause⟩ :=
    W.extendsActualChange h b o y counter
  have causeAtAttribute := F.layer.toThroughII.II06 g c a god cexists cmode ga ca
  have enjoysSameReason := F.layer.toThroughII.II06 g y a god yexists ymode ga ya
  exact ⟨b,x,y,o,i,z,c,a,direct,orig,counter,rep,seen,opp,more,fromIdea,opposed,stronger,
    cexists,cause,extension,enjoysSameReason.1,causeAtAttribute.1,enjoysSameReason.2.1⟩

end EthicaClosed.ThroughIIIAgency

#print axioms EthicaClosed.ThroughIIIAgency.IV07WithActualCounterStateCause
