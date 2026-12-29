import Lean.Replay
import Lean.Util.CollectAxioms

/- Recheck freshly exported declarations against pinned imports. Lean 4.19.0. -/
open Lean

def rejected {α : Type} (msg : String) : IO α := throw <| IO.userError msg

def expectedMate? (n : Name) : Option Name :=
  match n with
  | .str p s => if s.startsWith "expect_" then some (.str p (s.drop 7)) else none
  | _ => none

def checkTypes (env : Environment) (candidate expected : ConstantInfo) : IO Unit := do
  unless candidate.isTheorem && expected.isTheorem do
    rejected s!"expected theorem pair for {candidate.name}"
  unless candidate.levelParams.length == expected.levelParams.length do
    rejected s!"universe arity mismatch {candidate.name}"
  let v := expected.type.instantiateLevelParams expected.levelParams
      (candidate.levelParams.map mkLevelParam)
  match Kernel.isDefEq env {} candidate.type v with
  | .ok true => return ()
  | .ok false => rejected s!"type mismatch {candidate.name} vs {expected.name}"
  | .error _ => rejected s!"kernel comparison failed {candidate.name}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then rejected "no modules"
  let names := args.map String.toName
  let locals := names ++ names.map (fun n => (n.toString ++ "Types").toName)
  let mut roots := #[]
  let mut exports := #[]
  for n in locals do
    let (md, _) ← readModuleData (n.toString ++ ".olean")
    unless md.constNames == md.constants.map (·.name) do
      rejected s!"unmatched export names in {n}"
    if md.constants.isEmpty then rejected s!"empty export in {n}"
    for i in md.imports do
      if !locals.contains i.module then roots := roots.push i
    exports := exports.push (n, md)
    IO.println s!"INPUT {n} declarations={md.constants.size} imports={md.imports.map (·.module)}"
  let mut env ← importModules roots {} (trustLevel := 0) (loadExts := false)
  IO.println s!"BASE trust={env.header.trustLevel} pinnedImports={env.header.moduleNames.size}"
  let mut files := ""
  for n in env.header.moduleNames do
    if locals.contains n then rejected s!"local module smuggled into baseline {n}"
    files := files ++ n.toString ++ "\t" ++ (← findOLean n).toString ++ "\n"
  IO.FS.writeFile "base_paths.tsv" files
  let mut owners : Std.HashMap Name Name := {}
  let mut pairs : Array (Name × Name) := #[]
  let mut union : CollectAxioms.State := {}
  for (n, md) in exports do
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for c in md.constants do
      if c.isUnsafe || c.isPartial then rejected s!"skipped declaration forbidden {c.name}"
      if c matches .axiomInfo _ then rejected s!"local axiom forbidden {c.name}"
      if env.contains c.name || constants.contains c.name then
        rejected s!"duplicate declaration {c.name}"
      constants := constants.insert c.name c
      owners := owners.insert c.name n
    env ← Environment.replay constants env
    for c in md.constants do
      let some checked := env.find? c.name | rejected s!"missing declaration {c.name}"
      unless checked.type == c.type do rejected s!"changed export type {c.name}"
      union := (((CollectAxioms.collect c.name).run env).run union).2
      IO.println s!"CHECKED {n} {c.name} theorem={c.isTheorem} private={isPrivateName c.name}"
      if !names.contains n && c.isTheorem && !isPrivateName c.name then
        if let some mate := expectedMate? c.name then
          let some owner := owners[mate]? | rejected s!"unmatched expectation {c.name}"
          unless owner.toString ++ "Types" == n.toString do
            rejected s!"wrong actual module for {c.name}"
          let some actual := env.find? mate | rejected s!"absent theorem {mate}"
          checkTypes env actual checked
          pairs := pairs.push (mate, c.name)
          IO.println s!"TYPE_OK {owner} {mate} {c.name}"
    IO.println s!"REPLAY_OK {n} {md.constants.size}"
  for n in names do
    unless pairs.any fun p => owners[p.1]? == some n do
      rejected s!"no comparisons for {n}"
  for a in union.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      rejected s!"forbidden axiom in closure {a}"
  IO.println s!"ALLOWED_UNION {union.axioms}"
  IO.println s!"VERIFIED localConstants={owners.size} pairs={pairs.size}"
