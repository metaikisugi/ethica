namespace EthicaOriginalLocal

inductive II19Coordinate where
  | ownBody | renewerFirst | renewerSecond | bodilyAffection
  deriving DecidableEq

/-- Two distinct ongoing dependencies of the same living body. -/
def ii19Renewal (x : II19Coordinate) : Prop :=
  x = .renewerFirst ∨ x = .renewerSecond

def ii19BodyCause (source effect : II19Coordinate) : Prop :=
  ii19Renewal source ∧ effect = .ownBody

def ii19IdeaConnection := ii19BodyCause

/-- The body's ideational explanation is available qua outside
    causes and also qua this finite mind; those two qualifications
    are not assumed mutually exclusive. -/
def ii19QuaOutsideCauses (i : II19Coordinate) : Prop :=
  i = .ownBody ∧ ∀ c, ii19Renewal c → ii19IdeaConnection c i

def ii19QuaOwnMind (i : II19Coordinate) : Prop :=
  i = .ownBody ∨ i = .bodilyAffection

def ii19Perceives := ii19QuaOwnMind

theorem ii19RenewalDependenceDoesNotExcludeOwnMindQualification :
    II19Coordinate.renewerFirst ≠ II19Coordinate.renewerSecond ∧
    ii19Renewal .renewerFirst ∧ ii19Renewal .renewerSecond ∧
    (∀ c x, ii19BodyCause c x ↔ ii19IdeaConnection c x) ∧
    ii19QuaOutsideCauses .ownBody ∧ ii19QuaOwnMind .ownBody ∧
    (∀ i, ii19QuaOwnMind i ↔ ii19Perceives i) ∧
    ii19Perceives .ownBody ∧ ii19Perceives .bodilyAffection := by
  exact ⟨by decide,.inl rfl,.inr rfl,fun _ _ => Iff.rfl,
    ⟨rfl,fun _ h => ⟨h,rfl⟩⟩,.inl rfl,fun _ => Iff.rfl,.inl rfl,.inr rfl⟩

/-- If the distinct qualifications are exclusive on this exact token,
    the same-token version of II.11c excludes direct perception of it. -/
theorem ii19ExclusiveScopeExcludesPerception
    (outside own perceived : Prop) (isOutside : outside)
    (exclusive : outside → ¬ own) (ii11c : own ↔ perceived) :
    ¬ perceived := fun h => exclusive isOutside (ii11c.mpr h)

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii19RenewalDependenceDoesNotExcludeOwnMindQualification
#print axioms EthicaOriginalLocal.ii19ExclusiveScopeExcludesPerception
