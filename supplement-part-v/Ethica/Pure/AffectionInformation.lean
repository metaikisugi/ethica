import Ethica.Pure.AwarenessAndGrounds

namespace EthicaPure
universe u v
variable (S : SourceModel.{u})

/-- A single observational reading, on the same intrinsic case carrier
used in II.D2. Observational recoverability is not D4 adequacy. -/
def Recoverable {A : Type v} (report : S.N.IntrinsicCase → S.I.val.Idea)
    (feature : S.N.IntrinsicCase → A) : Prop :=
  ∃ read : S.I.val.Idea → A,
    ∀ w, S.N.intrinsicCaseAdmissible w → read (report w) = feature w

def Ambiguous {A : Type v} (report : S.N.IntrinsicCase → S.I.val.Idea)
    (feature : S.N.IntrinsicCase → A) : Prop :=
  ∃ w v, S.N.intrinsicCaseAdmissible w ∧ S.N.intrinsicCaseAdmissible v ∧
    report w = report v ∧ feature w ≠ feature v

theorem noRecoveryFromAnAmbiguity {A : Type v}
    (report : S.N.IntrinsicCase → S.I.val.Idea) (feature : S.N.IntrinsicCase → A)
    (witness : Ambiguous S report feature) : ¬ Recoverable S report feature := by
  rintro ⟨read,correct⟩
  obtain ⟨w,v,hw,hv,same,diff⟩ := witness
  exact diff ((correct w hw).symm.trans ((congrArg read same).trans (correct v hv)))

/-- II.24: variable component identity under fixed report. -/
theorem ii24ComponentIdentityIsNotRecovered
    (report : S.N.IntrinsicCase → S.I.val.Idea) (component : S.N.IntrinsicCase → S.I.val.Thing)
    (replaceable : Ambiguous S report component) : ¬ Recoverable S report component :=
  noRecoveryFromAnAmbiguity S report component replaceable

/-- II.25: the same affections may arise from distinguishable external
sources. This does not deny all information about the external body. -/
theorem ii25ExternalIdentityIsNotRecovered
    (report : S.N.IntrinsicCase → S.I.val.Idea) (origin : S.N.IntrinsicCase → S.I.val.Thing)
    (underidentified : Ambiguous S report origin) : ¬ Recoverable S report origin :=
  noRecoveryFromAnAmbiguity S report origin underidentified

/-- II.27: this time the hidden datum is the bodily profile, not the
identity of the external source. -/
theorem ii27BodyProfileIsNotRecovered
    (report : S.N.IntrinsicCase → S.I.val.Idea) (body : S.N.IntrinsicCase → S.I.val.Thing)
    (underidentified : Ambiguous S report body) : ¬ Recoverable S report body :=
  noRecoveryFromAnAmbiguity S report body underidentified

/-- II.28: a report cannot reconstruct the full tuple if one of its
components is underidentified. Directly uses the II.24/25/27
analysis via common projection, without conflating it with D4. -/
theorem ii28JointExplanatoryInputsAreNotRecovered
    (report : S.N.IntrinsicCase → S.I.val.Idea)
    (part external body : S.N.IntrinsicCase → S.I.val.Thing)
    (someGap : Ambiguous S report part ∨ Ambiguous S report external ∨ Ambiguous S report body) :
    ¬ Recoverable S report (fun w => (part w,external w,body w)) := by
  rintro ⟨read,correct⟩
  rcases someGap with g | g | g
  · exact ii24ComponentIdentityIsNotRecovered S report part g
      ⟨fun i => (read i).1,fun w hw => congrArg Prod.fst (correct w hw)⟩
  · exact ii25ExternalIdentityIsNotRecovered S report external g
      ⟨fun i => (read i).2.1,fun w hw => congrArg (fun a => a.2.1) (correct w hw)⟩
  · exact ii27BodyProfileIsNotRecovered S report body g
      ⟨fun i => (read i).2.2,fun w hw => congrArg (fun a => a.2.2) (correct w hw)⟩

/-- II.29 in a restricted reflexive interpretation: reflection only
recodes the first idea, and the targeted mental profile carries the
bodily profile. New information from other ideas invalidates this
premise and is not silently excluded from the source theorem. -/
theorem ii29ReencodingCannotSupplyMissingMentalProfile
    (report : S.N.IntrinsicCase → S.I.val.Idea) (reflect : S.I.val.Idea → S.I.val.Idea)
    (body mind : S.N.IntrinsicCase → S.I.val.Thing)
    (bodyFromMind : S.I.val.Thing → S.I.val.Thing)
    (retainsBody : ∀ w, S.N.intrinsicCaseAdmissible w → bodyFromMind (mind w) = body w)
    (gap : Ambiguous S report body) :
    ¬ Recoverable S (fun w => reflect (report w)) mind := by
  rintro ⟨read,correct⟩
  exact ii27BodyProfileIsNotRecovered S report body gap
    ⟨fun i => bodyFromMind (read (reflect i)),
      fun w hw => (congrArg bodyFromMind (correct w hw)).trans (retainsBody w hw)⟩

end EthicaPure
