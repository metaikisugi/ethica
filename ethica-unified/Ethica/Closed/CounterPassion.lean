import Ethica.Closed.PassionStrength

namespace EthicaClosed
open EthicaPartII

structure CounterPassionLaws (F : ThroughIIIAgency)
    (K : F.ConstitutionalContext) (A : (F.atConstitution K).AffectionLayer)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) (B : PassionStrengthLaws F K A V P L) where
  checked : F.M.Case → F.M.Thing → F.M.Thing → Prop
  removed : F.M.Case → F.M.Thing → F.M.Thing → Prop
  originalBodilyState : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  counterBodilyState : F.M.Case → F.M.Thing → F.M.Thing → F.M.Operation → F.M.Thing → Prop
  bodilyChecks : F.M.Case → F.M.Thing → F.M.Thing → Prop
  bodilyStronger : F.M.Case → F.M.Thing → F.M.Thing → Prop
  bodilyOpposite : F.M.Case → F.M.Thing → F.M.Thing → Prop
  fromBodilyIdea : F.M.Case → F.M.Thing → F.M.Idea → F.M.Thing → Prop
  affectOpposite : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  affectStronger : F.M.Case → F.M.Thing → F.M.Thing → F.M.Thing → Prop
  interventionHasBodilyEvent :
    ∀ w h e c b, F.N.directMindObject h b → B.contributesToEpisode w h e c →
      B.persistenceCompared w h e c → (checked w h e ∨ removed w h e) →
      ∃ x y o, originalBodilyState w h e x ∧ F.N.objectOccurrence b o ∧
        counterBodilyState w h b o y ∧
        (bodilyChecks w y x ∨ F.layer.conatus.destroys y x) ∧ bodilyStronger w y x
  checkingCountsAsOpposition : ∀ w x y, bodilyChecks w y x → bodilyOpposite w y x
  destructionOppositionAtEpisode :
    ∀ w h b e x y o, originalBodilyState w h e x → counterBodilyState w h b o y →
      F.layer.conatus.Contraries y x → bodilyOpposite w y x
  representedStatePreservesComparison :
    ∀ w h b e x y o i, originalBodilyState w h e x → counterBodilyState w h b o y →
      F.N.occurrenceRepresentedBy i b o → F.N.perceivesOccurrenceIdea h i →
      bodilyOpposite w y x → bodilyStronger w y x →
      ∃ z, fromBodilyIdea w h i z ∧ affectOpposite w h z e ∧ affectStronger w h z e

namespace ThroughIIIAgency
variable (F : ThroughIIIAgency) (K : F.ConstitutionalContext)
    (A : (F.atConstitution K).AffectionLayer)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) (B : PassionStrengthLaws F K A V P L)
    (D : CounterPassionLaws F K A V P L B)

theorem IV07 (w : F.M.Case) (h e g : F.M.Thing) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g)
    (atCase : B.inCase w h e) (passive : F.layer.affect.Suffers h e)
    (change : D.checked w h e ∨ D.removed w h e) :
    ∃ b x y o i z, F.N.directMindObject h b ∧ D.originalBodilyState w h e x ∧
      D.counterBodilyState w h b o y ∧ F.N.occurrenceRepresentedBy i b o ∧
      F.N.perceivesOccurrenceIdea h i ∧ D.bodilyOpposite w y x ∧ D.bodilyStronger w y x ∧
      D.fromBodilyIdea w h i z ∧ D.affectOpposite w h z e ∧ D.affectStronger w h z e := by
  obtain ⟨_,c,contrib,_,_,persist⟩ := F.IV05 K A V P L B w h e g human finite god atCase passive
  let C := F.atConstitution K
  obtain ⟨b,j,_,finiteBody,primary,tag,direct,_,_⟩ := C.II13 h g human finite.1 god
  obtain ⟨x,y,o,orig,occ,counter,relation,more⟩ :=
    D.interventionHasBodilyEvent w h e c b direct contrib persist change
  have opposite : D.bodilyOpposite w y x := by
    rcases relation with inhibits | kills
    · exact D.checkingCountsAsOpposition w x y inhibits
    · exact D.destructionOppositionAtEpisode w h b e x y o orig counter (F.layer.III05 y x kills)
  obtain ⟨i,rep,_,_,_,perceive⟩ := C.II12ForPrimary h g b human finite.1 god j primary tag finiteBody o occ
  obtain ⟨z,fromIdea,opposed,stronger⟩ :=
    D.representedStatePreservesComparison w h b e x y o i orig counter rep perceive opposite more
  exact ⟨b,x,y,o,i,z,direct,orig,counter,rep,perceive,opposite,more,fromIdea,opposed,stronger⟩

theorem IV07c (w : F.M.Case) (h e g : F.M.Thing) (human : F.N.human h)
    (finite : F.M.FiniteDeterminate h) (god : F.M.God g)
    (atCase : B.inCase w h e) (passive : F.layer.affect.Suffers h e)
    (change : D.checked w h e ∨ D.removed w h e) :
    ∃ b x y o i, F.N.directMindObject h b ∧ D.originalBodilyState w h e x ∧
      D.counterBodilyState w h b o y ∧ F.N.occurrenceRepresentedBy i b o ∧
      F.N.perceivesOccurrenceIdea h i ∧ D.bodilyOpposite w y x ∧ D.bodilyStronger w y x := by
  obtain ⟨b,x,y,o,i,_,direct,orig,counter,rep,perceive,opposite,more,_⟩ :=
    F.IV07 K A V P L B D w h e g human finite god atCase passive change
  exact ⟨b,x,y,o,i,direct,orig,counter,rep,perceive,opposite,more⟩

end ThroughIIIAgency
end EthicaClosed
