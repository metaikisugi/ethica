namespace EthicaOriginalLocal

inductive II23Object where
  | body | mind | affection | ofAffection
  deriving DecidableEq

/-- Real finite explanations for both primary objects, with the same
    pattern of explanation but different availability qua this mind. -/
def ii23Predecessor (x : II23Object) : II23Object :=
  match x with
  | .body => .affection
  | .mind => .ofAffection
  | x => x

def ii23Connection (c x : II23Object) : Prop := c = ii23Predecessor x
def ii23QuaThisMind (x : II23Object) : Prop := x ≠ .body
def ii23Direct (x : II23Object) := ii23QuaThisMind x

theorem ii23SameFinitePatternDoesNotTransferNegativeScope :
    ii23Connection .affection .body ∧ ii23Connection .ofAffection .mind ∧
    (∀ c, ii23Connection c .body ↔ c = .affection) ∧
    (∀ c, ii23Connection c .mind ↔ c = .ofAffection) ∧
    (∀ x, ii23QuaThisMind x ↔ ii23Direct x) ∧
    ¬ ii23Direct .body ∧ ii23Direct .mind := by
  exact ⟨rfl,rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,
    fun f => f rfl,II23Object.noConfusion⟩

/-- First-order own-body content and higher-order occurrence content can
    coexist even when the higher-order idea does not disclose the self. -/
def ii23Content (token aspect : II23Object) : Prop :=
  (token = .affection ∧ aspect = .body) ∨
  (token = .ofAffection ∧ aspect = .affection)

theorem ii23AttendingToAffectionDoesNotTransferSelfAspect :
    ii23Direct .affection ∧ ii23Direct .ofAffection ∧
    ii23Content .affection .body ∧ ii23Content .ofAffection .affection ∧
    ¬ ii23Content .ofAffection .mind := by
  refine ⟨II23Object.noConfusion,II23Object.noConfusion,.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,?_⟩
  rintro (⟨a,_⟩ | ⟨_,a⟩) <;> cases a

theorem ii23AlignedQualificationTransfersNegative
    (quaBody quaMind bodyPerceived mindPerceived : Prop)
    (bodyLink : quaBody ↔ bodyPerceived) (mindLink : quaMind ↔ mindPerceived)
    (aligned : quaMind → quaBody) (noBody : ¬ bodyPerceived) :
    ¬ mindPerceived :=
  fun h => noBody (bodyLink.mp (aligned (mindLink.mpr h)))

end EthicaOriginalLocal

#print axioms EthicaOriginalLocal.ii23SameFinitePatternDoesNotTransferNegativeScope
#print axioms EthicaOriginalLocal.ii23AttendingToAffectionDoesNotTransferSelfAspect
#print axioms EthicaOriginalLocal.ii23AlignedQualificationTransfersNegative
