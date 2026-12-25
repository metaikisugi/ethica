import Ethica.Pure.AffectCore

namespace EthicaPure

/-- Shared primitive coordinates only. No proof, bridge, new carrier,
or assertion that a Part IV or V main proposition is already true. -/
structure System extends SourceModel where
  affect : PartIII.Vocabulary toSourceModel.N
  externallyAttributed : I.val.Thing → I.val.Thing → I.val.Thing → I.val.Time → Prop
  enjoyed : I.val.Thing → I.val.Thing → I.val.Time → Prop
  saddened : I.val.Thing → I.val.Thing → I.val.Time → Prop
  useful : I.val.Thing → I.val.Thing → Prop
  knowsUtility : I.val.Thing → I.val.Thing → Prop
  obstruction : I.val.Thing → I.val.Thing → I.val.Thing → Prop
  knowsObstruction : I.val.Thing → I.val.Thing → I.val.Thing → Prop

namespace System

variable (S : System)

theorem givenCauseObtains (w : S.I.val.Case) (c : S.I.val.Thing)
    (t : EthicaTarget S.I.val.Thing S.I.val.Operation) (given : S.I.val.Given w c t) :
    S.I.val.obtains w t :=
  S.I.property.a3.1 w c t given

def Love (h cause episode : S.I.val.Thing) (t : S.I.val.Time) : Prop :=
  S.enjoyed h episode t ∧ S.externallyAttributed h cause episode t

def Hate (h cause episode : S.I.val.Thing) (t : S.I.val.Time) : Prop :=
  S.saddened h episode t ∧ S.externallyAttributed h cause episode t

theorem iiiLoveHateSourceRemoval
    (h c e : S.I.val.Thing) (t : S.I.val.Time)
    (noSource : ¬ S.externallyAttributed h c e t) :
    ¬ S.Love h c e t ∧ ¬ S.Hate h c e t :=
  ⟨fun love => noSource love.2, fun hate => noSource hate.2⟩

def Good (h x : S.I.val.Thing) : Prop :=
  S.useful h x ∧ S.knowsUtility h x

def Bad (h x : S.I.val.Thing) : Prop :=
  ∃ y, S.Good h y ∧ S.obstruction h x y ∧ S.knowsObstruction h x y

theorem noObstructionOfAnyGoodNotBad (h x : S.I.val.Thing)
    (unblocked : ∀ y, S.Good h y → ¬ S.obstruction h x y) : ¬ S.Bad h x :=
  fun ⟨y,good,blocked,_⟩ => unblocked y good blocked

/-- Same-episode fragment only. This exact reuse of Part III does not
entail a claim about other episodes or all fluctuation. -/
theorem v02SameEpisodeFragment (h c e : S.I.val.Thing) (t : S.I.val.Time)
    (noSource : ¬ S.externallyAttributed h c e t) :
    ¬ S.Love h c e t ∧ ¬ S.Hate h c e t :=
  S.iiiLoveHateSourceRemoval h c e t noSource

end System
end EthicaPure
#print axioms EthicaPure.System.givenCauseObtains
#print axioms EthicaPure.System.iiiLoveHateSourceRemoval
#print axioms EthicaPure.System.noObstructionOfAnyGoodNotBad
#print axioms EthicaPure.System.v02SameEpisodeFragment
