import Ethica.PartII.II09
import Ethica.I05I06Proof

namespace EthicaPartII.Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)

/-- The initial idea and the chosen proximate causal qualification are
    tied to the very same object. The printed text does not supply that
    identification merely by giving an arbitrary finite predecessor. -/
theorem II09cConditional (F : FiniteIdeaBridges T.val.val)
    (B : ObjectOccurrenceBridges T.val.val) (g x : S.val.val.Thing)
    (hg : S.val.val.God g) (hx : S.val.val.FiniteDeterminate x)
    (o : S.val.val.Operation) (ho : T.val.val.objectOccurrence x o)
    (j : S.val.val.Idea) (rj : S.val.val.ideatum j = .existence x) :
    ∃ i p, T.val.val.occurrenceRepresentedBy i x o ∧
      T.val.val.ideaConnection j i ∧ S.val.val.ideatum p = .existence x ∧
      S.val.val.causes (T.val.val.ideaMode p) (.existence (T.val.val.ideaMode i)) := by
  obtain ⟨root,full,actual,_⟩ := II03 S T g hg
  have ac := S.property.b13ActualCaseAdmissible
  obtain ⟨i,occ,sg,op⟩ := B.b09cComprehensiveIdeaCoversFormallyOperatingOccurrence
    g root x o j hg full (actual _ ac) rj hx ho
  obtain ⟨y,ri,causal⟩ := B.b09cOccurrenceHasCausalTarget x o i occ
  have linked := (II07 S T x y j i rj ri).mp causal
  let z : OperativeIdeaState T.val.val S.val.val.actualCase := ⟨(i,o),sg,op⟩
  obtain ⟨p,_,cause,_⟩ := II09OneStep S T F _ ac z
  exact ⟨i,p.val.1,occ,linked,
    B.b09cCausalEdgeAndFormalPredecessorAlign x o i j p.val.1 rj occ ho linked cause,cause⟩

/-- II.10: the setting half of D2 is enough once the necessity assigned
    to substance in I.7 is transported to the same intrinsic case. -/
theorem II10 (B : HumanEssenceBridges T.val.val)
    (h s : S.val.val.Thing) (hh : T.val.val.human h) (ss : S.val.val.Substance s) :
    ¬ T.val.val.EssentialByDoubleDependence s h := by
  intro ess
  obtain ⟨_,w,_,hw,_,absence⟩ := (T.val.property.a1 h hh).2
  exact absence ((ess w hw).1.mpr
    (B.b10SubstantialNecessitySurvivesIntrinsicRestriction s ss
      (EthicaPartI.Extended.I07 S s ss) w hw))

/-- II.10c: not just dependency on God but an actual non-substantial
    representative of the essence, classified through I.15 and I.25c. -/
theorem II10c (B : HumanEssenceBridges T.val.val)
    (h : S.val.val.Thing) (hh : T.val.val.human h) (actual : S.val.val.Exists h) :
    ∃ x g a, T.val.val.EssentialByDoubleDependence x h ∧
      S.val.val.Exists x ∧ S.val.val.God g ∧ S.val.val.InGod g x ∧
      S.val.val.ConceivedThroughGod g x ∧ S.val.val.AttributeOf a g ∧
      S.val.val.ofAttribute x a ∧ S.val.val.expressesAttributeDeterminately x a := by
  obtain ⟨x,hx,ess₀⟩ := B.b10cActualHumanHasEssenceRepresentative h hh actual
  have ess := (T.val.property.d2 x h).mp ess₀
  have ns : ¬ S.val.val.Substance x := fun ss => II10 S T B h x hh ss ess
  obtain ⟨g,hg,gact,inGod,_⟩ := EthicaPartI.Extended.I15 S
  obtain ⟨d,hd,expr⟩ := EthicaPartI.Extended.I25c S
  obtain ⟨_,_,_,uniq⟩ := EthicaPartI.Extended.I14c1 S
  have ac := S.property.b13ActualCaseAdmissible
  have gd : g = d := (uniq g (gact _ ac) hg.1).trans
    (uniq d (EthicaPartI.Extended.I11GivenCandidate S d hd _ ac) hd.1).symm
  have ne : x ≠ d := fun eq => ns (eq.symm ▸ hd.1)
  obtain ⟨_,a,ad,xa,det⟩ := expr x hx ne
  exact ⟨x,g,a,ess,hx,hg,(inGod x hx).1,(inGod x hx).2,gd.symm ▸ ad,xa,det⟩

/-- A route via I.11, stated only for the designated God. At the
    single A1 absence case, agreement with an admissible global case
    suffices. This agreement is not a consequence of I.11. -/
theorem II10ForGodFromAbsenceCaseAgreement (h g : S.val.val.Thing)
    (human : T.val.val.human h) (god : S.val.val.God g)
    (agreement : ∀ w, T.val.val.intrinsicCaseAdmissible w →
      ¬ T.val.val.intrinsicExists w h →
      ∃ u, S.val.val.isCase u ∧
        (S.val.val.existsIn u g → T.val.val.intrinsicExists w g)) :
    ¬ T.val.val.EssentialByDoubleDependence g h := by
  intro essential
  obtain ⟨_,w,_,admissible,_,absent⟩ := (T.val.property.a1 h human).2
  obtain ⟨u,valid,transport⟩ := agreement w admissible absent
  exact absent ((essential w admissible).1.mpr
    (transport (EthicaPartI.Extended.I11GivenCandidate S g god u valid)))

end EthicaPartII.Extended
#print axioms EthicaPartII.Extended.II09cConditional
#print axioms EthicaPartII.Extended.II10
#print axioms EthicaPartII.Extended.II10c
