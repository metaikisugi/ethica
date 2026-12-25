import Ethica.Closed.CausalUnderstandingOfAffects

namespace EthicaClosed

/-- Causal-subject form of V.17, independent of the presentation
interface used to record the subject's transitions. The exclusion
of transitions uses the actual I.20c2 proof, not adequacy of every
true idea that can be referred to God. -/
theorem V17ForRegisteredTransitions (I : EthicaPartI.ExtendedModel)
    {N : EthicaPartII.Vocabulary I.val.val} (A : EthicaPartIII.Vocabulary N)
    (registersTransition : I.val.val.Thing → Prop)
    (entire : ∀ g e, I.val.val.God g → A.causallyContributes g e → A.clearFromCauseAlone g e)
    (changeRequired : ∀ g, I.val.val.God g → registersTransition g →
      ∃ w v a, I.val.val.isCase w ∧ I.val.val.isCase v ∧ I.val.val.AttributeOf a g ∧
        I.val.val.attributeExpressedInCase w a g ∧ ¬ I.val.val.attributeExpressedInCase v a g)
    (g : I.val.val.Thing) (hg : I.val.val.God g) :
    (∀ e, ¬ A.Suffers g e) ∧ ¬ registersTransition g := by
  refine ⟨fun e received => received.2.2 (entire g e hg received.2.1),?_⟩
  intro event
  exact V17NoDivineExpressionChange I g hg (changeRequired g hg event)

end EthicaClosed

namespace EthicaClosed.ThroughIIIEmbodied

variable (F : ThroughIIIEmbodied) (A : ThroughIIConstitution.AffectionLayer F.C)
variable (E : EthicaPartIII.AffectiveRecall A.imagination) (D : AffectAttribution F A E)

/-- A separate, causal-subject route to V.17: involvement of an
inadequate finite perspective in divine thought does not make its
inadequacy a passion of God. The scope law is substantive. -/
structure DivineCausalSubjectScope where
  contributesOnlyAsEntireCause :
    ∀ g e, F.M.God g → F.affect.causallyContributes g e → F.affect.clearFromCauseAlone g e
  transitionRequiresChangeInDivineExpression :
    ∀ g e t, F.M.God g → (F.Felt A E D g e t .joy ∨ F.Felt A E D g e t .sadness) →
      ∃ w v a, F.M.isCase w ∧ F.M.isCase v ∧ F.M.AttributeOf a g ∧
        F.M.attributeExpressedInCase w a g ∧ ¬ F.M.attributeExpressedInCase v a g

theorem V17FromCausalSubject (J : DivineCausalSubjectScope F A E D)
    (g : F.M.Thing) (hg : F.M.God g) :
    (∀ e, ¬ F.affect.Suffers g e) ∧
      (∀ e t, ¬ F.Felt A E D g e t .joy ∧ ¬ F.Felt A E D g e t .sadness) := by
  let registered (x : F.M.Thing) := ∃ e t,
    F.Felt A E D x e t .joy ∨ F.Felt A E D x e t .sadness
  have restrictedResult := EthicaClosed.V17ForRegisteredTransitions F.C.toThroughII.I F.affect registered
    J.contributesOnlyAsEntireCause (fun x god ⟨e,t,event⟩ =>
      J.transitionRequiresChangeInDivineExpression x e t god event) g hg
  exact ⟨restrictedResult.1,fun e t => ⟨fun hy => restrictedResult.2 ⟨e,t,.inl hy⟩,fun hs => restrictedResult.2 ⟨e,t,.inr hs⟩⟩⟩


end EthicaClosed.ThroughIIIEmbodied
