import Ethica.Closed.PassivityFoundations

namespace EthicaClosed

structure FinitePassivityLaws (F : ThroughIIIAgency)
    (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) where
  soleChangesPossible : F.M.Thing → Prop
  permanentlySecured : F.M.Thing → Prop
  securedByFiniteSelf : F.M.Thing → Prop
  securedByInfinitePower : F.M.Thing → F.M.Thing → Prop
  orderInThoughtAndExtensionFromHumanView : F.M.Thing → F.M.Thing → F.M.Thing → Prop
  preservationAsDivineExpression : ∀ h g, F.N.human h → F.M.FiniteDeterminate h →
    F.M.God g → F.M.ultimateConserves g h → F.layer.conatus.SameOperativeProfile h →
    F.M.powerAspect g = F.M.essenceAspect g → L.naturalPart h
  soleScopeExcludesDestruction : ∀ h c, soleChangesPossible h →
    F.layer.conatus.destroys c h → F.layer.conatus.remainsWithin c h
  indestructiblePursuitSecuresPermanence : ∀ h, soleChangesPossible h →
    F.layer.conatus.tendsToPersist h → (∀ c, ¬ F.layer.conatus.destroys c h) →
    permanentlySecured h
  twoSourcesOfPermanentSecurity : ∀ h g, F.M.God g → permanentlySecured h →
    securedByFiniteSelf h ∨ securedByInfinitePower g h
  finiteSecurityExcludesExternalDestroyer : ∀ h c, securedByFiniteSelf h →
    P.stronger h c → ¬ P.canDestroy c h
  infiniteSecurityNeedsHumanView : ∀ g h, securedByInfinitePower g h →
    (∀ x, F.M.inIntellectScope x → F.M.followsFromNature g x) →
    ∀ x, F.M.inIntellectScope x → orderInThoughtAndExtensionFromHumanView g h x
  humanViewOfWholeOrderMakesImmediate : ∀ g h, F.M.God g →
    (∀ x, F.M.inIntellectScope x → orderInThoughtAndExtensionFromHumanView g h x) →
    ∃ a, F.M.AttributeOf a g ∧ F.M.followsDirectFromAttribute a h

namespace ThroughIIIAgency
variable (F : ThroughIIIAgency)

theorem IV04 (V : EthicaPartIV.Vocabulary F.layer.affect) (P : QualitativeExternalPower F V)
    (L : DependenceAtEffect F) (B : FinitePassivityLaws F V P L)
    (h g : F.M.Thing) (human : F.N.human h) (finite : F.M.FiniteDeterminate h) (singular : V.eligibleSingular h)
    (god : F.M.God g) (produced : F.M.produces g h) :
    L.naturalPart h ∧ ¬ B.soleChangesPossible h := by
  let I := F.layer.toThroughII.I
  have different := F.layer.finiteIndividualIsNotGod h finite g god
  have conserve := (EthicaPartI.Extended.I24c I g h god different finite.1 produced).2.2.1
  have sameProfile := (F.layer.III07 h finite).1
  have powerEssence := EthicaPartI.Extended.I34 I g god
  refine ⟨B.preservationAsDivineExpression h g human finite god conserve sameProfile powerEssence,?_⟩
  intro onlyOwn
  have noDestruction (c : F.M.Thing) (kills : F.layer.conatus.destroys c h) : False :=
    F.layer.III04 h c finite.1 kills (B.soleScopeExcludesDestruction h c onlyOwn kills)
  have permanent := B.indestructiblePursuitSecuresPermanence h onlyOwn (F.layer.III06 h finite) noDestruction
  rcases B.twoSourcesOfPermanentSecurity h g god permanent with self | infinite
  · obtain ⟨c,_,_,more,canKill⟩ := (F.IV03 V P h singular).1
    exact B.finiteSecurityExcludesExternalDestroyer h c self more canKill
  · have whole := B.infiniteSecurityNeedsHumanView g h infinite (EthicaPartI.Extended.I16 I g god).1
    obtain ⟨a,attr,direct⟩ := B.humanViewOfWholeOrderMakesImmediate g h god whole
    have unlimited := (EthicaPartI.Extended.I21 I g a h god attr direct).1
    obtain ⟨k,hk⟩ := finite.2.2
    exact unlimited k hk

end ThroughIIIAgency
end EthicaClosed
