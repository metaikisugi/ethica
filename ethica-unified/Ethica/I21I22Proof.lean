import Ethica.I19I20Proof

namespace EthicaPartI.Extended
variable (S : ExtendedModel)

/-- First reductio, CNR 835–852. D2 supplies one limiter of the same
    kind, not yet a counterview. That transition is separately named. -/
theorem I21FiniteReductio (g : S.val.val.Thing) (a : S.val.val.Attribute)
    (base : Option S.val.val.Thing) (x : S.val.val.Thing)
    (hg : S.val.val.God g) (ha : S.val.val.AttributeOf a g)
    (follows : S.val.val.RawAttributeConsequence a base x)
    (stableBase : ∀ m, base = some m → S.val.val.StableInfiniteEffect m) :
    S.val.val.UnlimitedInKind x := by
  rintro k ⟨y,diff,kind,limit⟩
  obtain ⟨v,view,baseHolds,limitsView⟩ :=
    S.property.b21FiniteLimiterSuppliesAlternativeView g a base x k y hg ha follows stableBase diff kind limit
  exact (S.property.b21LimitingViewDoesNotConstituteEffect a v x k y limitsView diff limit)
    (S.property.b21ConsequenceUniformInViews g a base x hg ha follows v view baseHolds)

/-- Second reductio, CNR 853–866. At the claimed absent time, the
    attribute (and, for I.22, the chosen modification) still obtains. -/
theorem I21DurationReductio (g : S.val.val.Thing) (a : S.val.val.Attribute)
    (base : Option S.val.val.Thing) (x : S.val.val.Thing)
    (hg : S.val.val.God g) (ha : S.val.val.AttributeOf a g)
    (follows : S.val.val.RawAttributeConsequence a base x)
    (modifiedAlways : ∀ m, base = some m → S.val.val.EndlesslyDurable m) :
    S.val.val.EndlesslyDurable x := by
  classical
  intro w hw t
  apply Classical.byContradiction
  intro absent
  have attrPresent := S.property.b21AttributePresentAtAllTimes g a hg ha
    (I11GivenCandidate S g hg) ((I19 S g hg).2 a ha)
    (fun u v hu hv => (I20c2 S g hg u v hu hv).2 a ha) w hw t
  have basePresent : S.val.val.AttributeBaseAtTime g a base w t := by
    cases base with
    | none => exact ⟨attrPresent,trivial⟩
    | some m => exact ⟨attrPresent,modifiedAlways m rfl w hw t⟩
  exact absent (S.property.b21ConsequencePresentWheneverBaseIs g a base x hg ha follows w hw t basePresent)

theorem I21 : S.val.val.I21Statement := by
  intro g a x hg ha follows
  have duration := I21DurationReductio S g a none x hg ha follows (fun _ h => Option.noConfusion h)
  exact ⟨I21FiniteReductio S g a none x hg ha follows (fun _ h => Option.noConfusion h),duration,
    S.property.b21UnboundedDurationSupportsCaseExistence x duration⟩

/-- The same reductios are called on the modified base, not on an
    independent substitute theory or a proof of I.21 supplied by hand. -/
theorem I22 : S.val.val.I22Statement := by
  intro g a m x hg ha assigned stable follows
  have duration := I21DurationReductio S g a (some m) x hg ha ⟨assigned,follows⟩
    (fun _ h => (Option.some.inj h) ▸ stable.2.1)
  exact ⟨I21FiniteReductio S g a (some m) x hg ha ⟨assigned,follows⟩
    (fun _ h => (Option.some.inj h) ▸ stable),duration,
    S.property.b21UnboundedDurationSupportsCaseExistence x duration⟩

end EthicaPartI.Extended
