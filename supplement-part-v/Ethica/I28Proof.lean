import Ethica.I26I27

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

theorem I28FinitePredecessor (w : S.val.val.Case) (hw : S.val.val.isCase w)
    (n : S.val.val.FiniteOperativeState w) :
    ∃ p, S.val.val.FiniteOperativePredecessor w p n := by
  rcases n with ⟨⟨x,op⟩,hn⟩
  obtain ⟨g,hg,determines,_⟩ := I26 S
  have different : x ≠ g := by
    intro same
    obtain ⟨k,hk⟩ := hn.1.2.2
    exact (I08 S g hg.1).2 k (same ▸ hk)
  have hxScope := S.property.b18ActualEffectInIntellectScope g x hg hn.1.1 different
  have production := S.property.b28ActualFiniteDivineEffectIsProduced g x hg hn.1 (I16c1 S g hg x hxScope)
  have conserved := (I24c S g x hg different hn.1.1 production).2.2.2
  obtain ⟨d,hd,info⟩ := I25c S
  obtain ⟨h,_,hr,unique⟩ := I14c1 S
  have act (e : S.val.val.Thing) (he : S.val.val.God e) : S.val.val.Exists e :=
    I11GivenCandidate S e he S.val.val.actualCase S.property.b13ActualCaseAdmissible
  have align := (unique d (act d hd) hd.1).trans (unique g (act g hg) hg.1).symm
  obtain ⟨aff,a,ha,xa,_⟩ := info x hn.1.1 (fun eq => different (eq.trans align))
  have attr : S.val.val.AttributeOf a g := align ▸ ha
  rcases S.property.b28FiniteModeExplanatoryCases g w a x op hg hw attr
      (align ▸ aff) xa hn.1 (determines w x op hw hn.2) conserved with
    direct | ⟨p,pa,derived,stable | finite⟩
  · obtain ⟨k,hk⟩ := hn.1.2.2
    exact False.elim ((I21 S g a x hg attr direct).1 k hk)
  · obtain ⟨k,hk⟩ := hn.1.2.2
    exact False.elim ((I22 S g a p x hg attr pa stable derived).1 k hk)
  · obtain ⟨ne,existsCause,actionCause,next,determinate⟩ :=
      S.property.b28FiniteModifierDeterminesBoth a w p x op hw finite hn.1 pa derived
    exact ⟨⟨(p,next),finite,determinate⟩,ne,existsCause,actionCause⟩

/-- A predecessor for every finite operative state yields a sequence
    by ordinary recursion. It does not by itself imply pairwise distinct
    states or a contradiction to the separately scoped I.23. -/
theorem I28 : S.val.val.I28Statement := by
  classical
  intro w hw n
  let step (x : S.val.val.FiniteOperativeState w) := Classical.choose (I28FinitePredecessor S w hw x)
  let chain : Nat → S.val.val.FiniteOperativeState w := Nat.rec n (fun _ x => step x)
  exact ⟨chain,rfl,fun i => Classical.choose_spec (I28FinitePredecessor S w hw (chain i))⟩

/-- The section of I.28's scholium concerning a remote cause:
    a produced singular thing is neither causally disconnected from
    the divine nor conceived independently of it. This does not identify
    the immediate finite cause with God. -/
theorem I28ScholNonremoteConservation :
    ∃ g, S.val.val.God g ∧ ∀ x, S.val.val.Exists x → x ≠ g → S.val.val.produces g x →
      S.val.val.InGod g x ∧ S.val.val.ConceivedThroughGod g x ∧ S.val.val.ultimateConserves g x := by
  obtain ⟨g,hg,_,things,_⟩ := I15 S
  exact ⟨g,hg,fun x hx ne prod => ⟨(things x hx).1,(things x hx).2,
    (I24c S g x hg ne hx prod).2.2.1⟩⟩

end EthicaPartI.Extended
