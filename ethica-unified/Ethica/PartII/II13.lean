import Ethica.PartII.II11II12

namespace EthicaPartII.Extended
variable (S : EthicaPartI.ExtendedModel) (T : ExtendedModel S)
variable (H : HumanEssenceBridges T.val.val) (B : MindConstitutionBridges T.val.val)
variable (P : MindPartBridges T.val.val) (F : FiniteIdeaBridges T.val.val)
variable (O : ObjectOccurrenceBridges T.val.val) (D : MindBodyBridges T.val.val)
include H B P F O D

theorem II13BodyObject (h g : S.val.val.Thing) (hh : T.val.val.human h)
    (actual : S.val.val.Exists h) (hg : S.val.val.God g) :
    ∃ b aff j, T.val.val.Body b ∧ S.val.val.FiniteDeterminate b ∧
      T.val.val.sensedAffection h b aff ∧ T.val.val.primaryIdeaFor j h ∧
      S.val.val.ideatum j = .existence b ∧ T.val.val.directMindObject h b := by
  obtain ⟨b,aff,k,o,body,finite,sense,rk,ho,perceives⟩ := D.b13SensedBodySample h hh actual
  obtain ⟨j,x,hp,_,rj,hx⟩ := II11 S T H B h hh actual
  obtain ⟨i,_,occur,_,_,_⟩ := II09cConditional S T F O g b hg finite o ho k rk
  have divine := ((II11c S T H B P h hh actual).2 i).mpr (perceives i occur)
  have same : x = b := Classical.byContradiction (fun diff =>
    D.b13DifferentPrimaryObjectExcludesQuaMind h x b o i j hp rj diff occur divine)
  have rb : S.val.val.ideatum j = .existence b := same ▸ rj
  exact ⟨b,aff,j,body,finite,sense,hp,rb,D.b13ActualPrimaryTargetIsDirect h j b hp rb finite⟩

/-- I.36 supplies a real effect, not one excluded by II.A5. The effect
    is moved into the domain of II.A5 only through the explicit bridge. -/
theorem II13 (h g : S.val.val.Thing) (hh : T.val.val.human h)
    (actual : S.val.val.Exists h) (hg : S.val.val.God g) :
    ∃ b aff j, T.val.val.Body b ∧ S.val.val.FiniteDeterminate b ∧
      T.val.val.sensedAffection h b aff ∧ T.val.val.primaryIdeaFor j h ∧
      S.val.val.ideatum j = .existence b ∧ T.val.val.directMindObject h b ∧
      (∀ x, T.val.val.directMindObject h x → x = b) := by
  obtain ⟨b,aff,j,body,finite,sense,hp,rj,bd⟩ := II13BodyObject S T H B P F O D h g hh actual hg
  refine ⟨b,aff,j,body,finite,sense,hp,rj,bd,?_⟩
  intro x xd
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,hk,rk,hx⟩ := D.b13DirectObjectHasFiniteConstitutiveIdea h x xd
  obtain ⟨y,ey⟩ := EthicaPartI.Extended.I36 S x hx.1
  obtain ⟨o,occur,sy,shows,noBody,noThought⟩ :=
    D.b13DistinctObjectHasPerceptuallyDisallowedEffect h b x y hh body bd xd ne ey
  obtain ⟨i,rep,p⟩ := II12ForPrimary S T H B P F O h g x hh actual hg k hk rk hx o occur
  exact (T.val.property.a5 h y hh sy (shows i rep p)).elim noBody noThought

theorem II13c (h g : S.val.val.Thing) (hh : T.val.val.human h)
    (actual : S.val.val.Exists h) (hg : S.val.val.God g) :
    ∃ b j aff, T.val.val.humanComposedOf h b j ∧ S.val.val.Exists b ∧
      T.val.val.sensedAffection h b aff := by
  obtain ⟨b,aff,j,body,finite,sense,hp,rb,_,_⟩ := II13 S T H B P F O D h g hh actual hg
  exact ⟨b,j,aff,D.b13cPrimaryIdeaAndSensedBodyConstituteHuman h b j aff hh sense body hp rb,
    finite.1,sense⟩

end EthicaPartII.Extended
#print axioms EthicaPartII.Extended.II13
#print axioms EthicaPartII.Extended.II13c
