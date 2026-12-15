#!/bin/zsh
# From lean/: STUBS=/path/to/pristine/tree NS=GClosure.Example ./verify.sh GClosure/Example/File.lean
# Use only with trusted files and dependencies. Elaboration can execute Lean code.
set -eu
if (( $# != 1 )) || [[ -z "${STUBS:-}" || -z "${NS:-}" ]]; then
  print -u2 'usage: STUBS=<tree> NS=<namespace> ./verify.sh <relative/path.lean>'
  exit 2
fi
file=$1
stub=$STUBS/$file
if [[ $file != *.lean || $file = /* || /$file/ = */../* || ! -f $file || ! -f $stub || $file -ef $stub ]]; then
  print -u2 -r -- "expected a relative Lean file and a distinct pristine stub: $file, $stub"
  exit 2
fi

# Use the project's pinned frontend. The process status is the verifier status.
exec lake env lean --run /dev/stdin "$stub" "$file" "$NS" <<'LEAN'
import Lean
open Lean Lean.Elab

def checkMessages (msgs : MessageLog) : IO Unit := do
  if msgs.hasErrors then
    for msg in msgs.toList do
      if msg.severity == .error then IO.eprintln (← msg.toString)
    throw <| IO.userError "compilation failed"

-- Inspect parsed tokens so examples in comments, docstrings and strings are inert.
partial def forbidden : Syntax → Option String
  | .node _ _ args => args.findSome? forbidden
  | .atom _ t => if ["sorry", "admit", "axiom", "native_decide", "unsafe", "opaque",
      "set_option", "macro", "macro_rules", "elab", "elab_rules", "syntax", "notation",
      "infix", "infixl", "infixr", "prefix", "postfix", "attribute", "initialize",
      "builtin_initialize", "run_cmd", "#exit", "extern", "implemented_by"].contains t then some t else none
  | .ident _ _ n _ => if [`implemented_by, `extern, `sorryAx, `native_decide].contains n
      then some n.toString else none
  | _ => none

-- Require the same imports and reuse the stub environment. Each file starts with
-- a fresh command state, so no declaration from the stub can supply a proof.
unsafe def elaborateFile (path : String) (modName : Name) (base? : Option Environment) :
    IO (Environment × Environment) := do
  let ctx := Parser.mkInputContext (← IO.FS.readFile path) path
  let (header, ps, msgs) ← Parser.parseHeader ctx
  checkMessages msgs
  let opts := Elab.async.set {} false
  let env ← match base? with
    | some base => do
      unless base.header.isModule == HeaderSyntax.isModule header &&
          base.header.imports == HeaderSyntax.imports header do
        throw <| IO.userError "changed module header or imports"
      pure base
    | none => do
      -- As in Lean's CLI, allow initializers from the trusted imports.
      enableInitializersExecution
      let (env, msgs) ← processHeader header opts msgs ctx (mainModule := modName) (leakEnv := true)
      checkMessages msgs
      pure env
  let r ← IO.processCommands ctx ps (Command.mkState env msgs opts)
  checkMessages r.commandState.messages
  if base?.isSome then
    for cmd in r.commands do
      if let some token := forbidden cmd then
        let pos := ctx.fileMap.toPosition (cmd.getPos?.getD 0)
        throw <| IO.userError s!"{path}:{pos.line}: forbidden construct '{token}'"
  return (env, r.commandState.env)

-- Stage two of the kernel map contains only declarations made in this file.
def locals (env : Environment) : NameMap ConstantInfo :=
  env.constants.foldStage2 (fun acc n ci => acc.insert n ci) ({} : NameMap ConstantInfo)

def exportedKind (env : Environment) (n : Name) : Option ConstantKind :=
  ((env.setExporting true).find? n).map ConstantKind.ofConstantInfo

-- Lean generates some declarations only when a proof requests them, e.g.
-- the equation theorem f.eq_1. They need an axiom check but no stub entry.
def generated (env : Environment) (n : Name) : Bool :=
  (privateToUserName n).isInternalOrNum || isReservedName env n

def compareFiles (ref actual : Environment) (ns : Name) : IO Unit := do
  unless ref.header.isModule == actual.header.isModule do
    throw <| IO.userError "changed module header"
  let expected := locals ref
  let found := locals actual
  let mut count := 0
  for (n, ci) in expected do
    if generated ref n then continue
    let some other := found.find? n | throw <| IO.userError s!"missing declaration '{n}'"
    unless ConstantKind.ofConstantInfo ci == ConstantKind.ofConstantInfo other &&
        exportedKind ref n == exportedKind actual n &&
        Meta.isInstanceCore ref n == Meta.isInstanceCore actual n &&
        isNoncomputable ref n == isNoncomputable actual n &&
        ci.levelParams == other.levelParams && Expr.equal ci.type other.type do
      throw <| IO.userError s!"changed signature or visibility of '{n}'"
    if let .defnInfo d := ci then
      let .defnInfo d' := other | throw <| IO.userError s!"expected a definition '{n}'"
      unless d.hints.isAbbrev == d'.hints.isAbbrev && Expr.equal d.value d'.value do
        throw <| IO.userError s!"changed definition '{n}'"
    if ns.isPrefixOf n then count := count + 1
  if count == 0 then throw <| IO.userError s!"no stub declarations in namespace '{ns}'"
  -- Audit even private helpers and generated declarations for transitive axioms.
  for (n, _) in found do
    if !expected.contains n && !isPrivateName n && !generated actual n then
      throw <| IO.userError s!"unexpected public declaration '{n}'"
    let (axs, _) ← (collectAxioms n : CoreM _).toIO {fileName := "", fileMap := default} {env := actual}
    for ax in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throw <| IO.userError s!"'{n}' depends on disallowed axiom '{ax}'"
  IO.println s!"verified {count} declarations in '{ns}', all local dependencies use standard axioms only"

unsafe def main (args : List String) : IO UInt32 := do
  try
    let [stub, file, ns] := args | throw <| IO.userError "expected stub, candidate and namespace"
    -- Use the candidate's module name for both files, including private names.
    let modName ← moduleNameOfFileName file none
    let (base, ref) ← elaborateFile stub modName none
    let (_, actual) ← elaborateFile file modName (some base)
    compareFiles ref actual (if ns == "_root_" then .anonymous else ns.toName)
    return 0
  catch e =>
    IO.eprintln s!"verification failed: {e}"
    return 1
LEAN
