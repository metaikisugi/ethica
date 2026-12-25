import Ethica.Closed.FormalIdeas
import Lean.Elab.Command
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

private def sameToken := `EthicaPartII.BridgeAxioms.b04SameComprehensiveContentSeparatesIdeaTokens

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
  if (env.find? sameToken).isNone then throwError "Wrong identity-bridge name: {sameToken}"
  let fixed := closure env `EthicaClosed.ThroughII.II04FixedContent
  let content := closure env `EthicaClosed.ThroughII.II04UniqueContent
  let token := closure env `EthicaClosed.ThroughII.II04
  unless !(fixed.contains sameToken) && !(content.contains sameToken) &&
      token.contains sameToken && token.contains `EthicaClosed.ThroughII.II04UniqueContent do
    throwError "Identity dependency differs from the stated separation."
  logInfo "II.4: fixed/unique represented content does not use the token-identity field; numerical uniqueness uses it and the content theorem."
  let localName := `EthicaClosed.ComprehensiveContentLaws.uniqueContent
  let some entry := env.find? localName | throwError "Missing local content theorem"
  let noFullPack := fun names : NameSet =>
    !(names.contains `EthicaClosed.ThroughII) &&
    !(names.contains `EthicaPartII.ExtendedModel) &&
    !(names.contains `EthicaPartII.BridgeAxioms) &&
    !(names.contains sameToken)
  unless noFullPack (namesIn env entry.type {}) && noFullPack (closure env localName) do
    throwError "Local content theorem unexpectedly relies on the full Part II package"
  logInfo "Local II.4 content theorem: neither the type nor the transitive proof body uses the full Part II package or its token-identity field."
