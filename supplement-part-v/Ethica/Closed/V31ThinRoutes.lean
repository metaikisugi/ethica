import Ethica.Closed.ScopedDivineEncounter
import Ethica.Closed.EmbodiedEffort
import Ethica.Closed.CommonUnderstanding
import Lean.Elab.Command

namespace EthicaClosed.ThroughIIConstitution
variable (F : ThroughIIConstitution)

/-- Factor the non-epistemic part of V.30 through the actual
II.13 body and I.15, before introducing a Part V epistemic record. -/
theorem ownBodyAndMindDependOnSameGod (h b : F.M.Thing)
    (human : F.N.human h) (actual : F.M.Exists h)
    (direct : F.N.directMindObject h b) :
    ∃ g, F.M.God g ∧ F.M.Exists b ∧ F.M.InGod g h ∧
      F.M.ConceivedThroughGod g h ∧ F.M.InGod g b ∧ F.M.ConceivedThroughGod g b := by
  obtain ⟨g,hg,_,conception,_⟩ := EthicaPartI.Extended.I15 F.toThroughII.I
  obtain ⟨c,_,_,finite,_,_,_,unique,_⟩ := F.II13 h g human actual hg
  have actualBody : F.M.Exists b := (unique b direct).symm ▸ finite.1
  obtain ⟨inGod,through⟩ := conception h actual
  obtain ⟨bodyInGod,bodyThrough⟩ := conception b actualBody
  exact ⟨g,hg,actualBody,inGod,through,bodyInGod,bodyThrough⟩

/-- Retain both recognition inputs while concluding structural
dependence of those exact referents. Only a bare recognition relation
occurs in the type: no V.30 registration field is assumed, even as an
unused member of a surrounding record. -/
theorem V30OwnBodyStructuralReading
    (recognizes : F.M.Thing → F.M.Thing → F.M.Idea → Prop)
    (h b : F.M.Thing) (self episode : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (direct : F.N.directMindObject h b)
    (selfSeen : recognizes h h self) (bodySeen : recognizes h b episode) :
    ∃ g, F.M.God g ∧ recognizes h h self ∧ recognizes h b episode ∧
      F.M.InGod g h ∧ F.M.ConceivedThroughGod g h ∧
      F.M.InGod g b ∧ F.M.ConceivedThroughGod g b := by
  obtain ⟨g,hg,_,inh,th,inhb,tb⟩ := F.ownBodyAndMindDependOnSameGod h b human actual direct
  exact ⟨g,hg,selfSeen,bodySeen,inh,th,inhb,tb⟩

end EthicaClosed.ThroughIIConstitution
#print axioms EthicaClosed.ThroughIIConstitution.V30OwnBodyStructuralReading


namespace EthicaClosed.ThroughIIConstitution
open EthicaPartII
variable (F : ThroughIIConstitution)

/-- Same finite body, divine feature and attribute-reading relation.
No Part V epistemic record is required for this seed theorem. -/
structure AttributeSeedReading
    {Q : EssenceInvolvementBridges F.N} {C : F.ScopedEncounterContent}
    (D : F.ScopedFeatureProjection Q C) where
  representsAttributeEssence : F.M.Thing → F.M.Attribute → F.M.Idea → Prop
  align : ∀ g k, F.M.God g → D.reflectsFeature k (D.divineFeature g) →
    ∃ a, F.M.AttributeOf a g ∧ representsAttributeEssence g a k

theorem V31AttributeSeedWithThinRecognition
    (Q : EssenceInvolvementBridges F.N) (C : F.ScopedEncounterContent)
    (D : F.ScopedFeatureProjection Q C) (R : F.AttributeSeedReading D)
    (recognizes : F.M.Thing → F.M.Thing → F.M.Idea → Prop)
    (h b e : F.M.Thing) (o : F.M.Operation) (self episode image : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h) (direct : F.N.directMindObject h b)
    (selfSeen : recognizes h h self) (bodySeen : recognizes h b episode)
    (external : F.N.Body e) (cause : F.M.causes e (.operation b o))
    (rep : F.N.occurrenceRepresentedBy image b o) (seen : F.N.perceivesOccurrenceIdea h image) :
    ∃ g a k, F.M.God g ∧ F.M.AttributeOf a g ∧
      recognizes h h self ∧ recognizes h b episode ∧ F.M.ConceivedThroughGod g h ∧
      F.M.ConceivedThroughGod g b ∧ R.representsAttributeEssence g a k ∧
      F.N.perceivesOccurrenceIdea h k ∧ F.N.AdequateIdea k := by
  obtain ⟨g,hg,rs,rb,_,th,_,tb⟩ :=
    F.V30OwnBodyStructuralReading recognizes h b self episode human actual direct selfSeen bodySeen
  obtain ⟨u,j,body,finite,_,tag,_,unique,_⟩ := F.II13 h g human actual hg
  have eq : b = u := unique b direct
  subst b
  obtain ⟨_,_,_,k,feature,kSeen,kAdequate⟩ :=
    F.II46ThroughScopedEncounter Q C D h g u u e o j image hg finite tag body external cause rep seen
  obtain ⟨a,atG,contents⟩ := R.align g k hg feature
  exact ⟨g,a,k,hg,atG,rs,rb,th,tb,contents,kSeen,kAdequate⟩

end EthicaClosed.ThroughIIConstitution

namespace EthicaClosed.ThroughIIIEmbodied
open EthicaPartII
variable (F : ThroughIIIEmbodied)

/-- Only Parts II and III structures are needed for an actual,
co-indexed derivation and trace. This does not assert that the mind
is the cause of the conclusion *qua eternal*. -/
theorem V31ThinAdequateCauseOfTracedMode
    (D : DerivationBridges F.N) (A : ScopedAgencyLaws F.affect)
    (h : F.M.Thing) (k q : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (seen : F.N.perceivesOccurrenceIdea h k) (adequate : F.N.AdequateIdea k)
    (step : D.followsInMind [k] q h) (trace : A.causedThroughIdea h q (F.N.ideaMode q)) :
    F.N.perceivesOccurrenceIdea h q ∧ F.N.AdequateIdea q ∧
      F.affect.AdequateCause h (F.N.ideaMode q) := by
  have ⟨seenQ,adequateQ⟩ := F.C.II40 D h [k] q human actual step (by
    intro i mem
    have eq := List.mem_singleton.mp mem
    subst i
    exact ⟨seen,adequate⟩)
  let L : ThroughIIIAgency :=
    ⟨F.persistence,A,F.C.humanOrigin,F.C.constitution,F.C.partInIntellect⟩
  have act := ((L.III01 h q human actual seenQ).2 (F.N.ideaMode q) trace).1 adequateQ
  exact ⟨seenQ,adequateQ,act.2⟩

end EthicaClosed.ThroughIIIEmbodied

#print axioms EthicaClosed.ThroughIIConstitution.V31AttributeSeedWithThinRecognition
#print axioms EthicaClosed.ThroughIIIEmbodied.V31ThinAdequateCauseOfTracedMode

open Lean Elab Command

private partial def namesIn (env : Environment) : Expr → NameSet → NameSet
  | .const n _, acc => acc.insert n
  | .app f a, acc => namesIn env f (namesIn env a acc)
  | .lam _ t b _, acc => namesIn env t (namesIn env b acc)
  | .forallE _ t b _, acc => namesIn env t (namesIn env b acc)
  | .letE _ t v b _, acc => namesIn env t (namesIn env v (namesIn env b acc))
  | .mdata _ b, acc => namesIn env b acc
  | .proj n ix b, acc =>
    let r := (namesIn env b acc).insert n
    match (getStructureFields env n)[ix]? with
    | some field => r.insert (n ++ field)
    | none => r
  | _, acc => acc

private def ours (n : Name) : Bool :=
  n.toString.startsWith "Ethica" || n.toString.startsWith "_private.Ethica."


/-- Check resolved constants rather than searching tactic text. Walk
project theorem and definition bodies, not unrelated proofs stored
in the same bridge record. -/
private def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut pos := 0
  while pos < todo.size do
    let n := todo[pos]!
    pos := pos + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    let body := match c with
      | .thmInfo k => some k.value
      | .defnInfo k => some k.value
      | .opaqueInfo k => some k.value
      | _ => none
    if let some e := body then
      todo := todo ++ ((namesIn env e {}).toList.filter ours).toArray
  return seen





run_cmd do
  let env ← getEnv
  let seed := `EthicaClosed.ThroughIIConstitution.V31AttributeSeedWithThinRecognition
  let trace := `EthicaClosed.ThroughIIIEmbodied.V31ThinAdequateCauseOfTracedMode
  let deny := [`EthicaClosed.ThroughVEternalKnowledge, `EthicaClosed.ThroughVEternal,
     `EthicaPartV.AspectKnowledge,
     `EthicaPartV.AspectKnowledge.b30RecognizingDivineDependenceInSameIdea]
  for n in [seed,trace] do
    let some info := env.find? n | throwError "Thin V.31 theorem missing: {n}"
    let typeNames := namesIn env info.type {}
    let deps := closure env n
    unless deny.all (fun x => !typeNames.contains x && !deps.contains x) do
      throwError "The V.31 route retained the Part V package in its type or proof: {n}"
  logInfo "Both V.31 routes exclude the Part V package in their theorem types and transitive proof dependencies."

namespace EthicaClosed.ThroughIIConstitution
variable (F : ThroughIIConstitution)

/-- When the two targets are explicit, an idea of the mind's own
bodily essence cannot literally be the idea of divine essence used
as the attribute seed. This does not forbid a derivation between
the two or a common basis for them. -/
theorem V31OwnEpisodeNotDivineSeed
    (h b g : F.M.Thing) (episode seed : F.M.Idea)
    (human : F.N.human h) (actual : F.M.Exists h)
    (direct : F.N.directMindObject h b) (god : F.M.God g)
    (ownTarget : F.M.ideatum episode = .essence b)
    (divineTarget : F.M.ideatum seed = .essence g) :
    b ≠ g ∧ episode ≠ seed := by
  obtain ⟨c,_,_,finite,_,_,_,unique,_⟩ := F.II13 h g human actual god
  have finiteB : F.M.FiniteDeterminate b := (unique b direct).symm ▸ finite
  have distinct : b ≠ g := by
    intro eq
    obtain ⟨k,limit⟩ := finiteB.2.2
    exact (EthicaPartI.Extended.I08 F.toThroughII.I g god.1).2 k (eq ▸ limit)
  refine ⟨distinct,?_⟩
  intro eq
  have both : F.M.ideatum episode = .essence g := eq.symm ▸ divineTarget
  exact distinct (EthicaTarget.essence.inj (ownTarget.symm.trans both))

end EthicaClosed.ThroughIIConstitution
#print axioms EthicaClosed.ThroughIIConstitution.V31OwnEpisodeNotDivineSeed
