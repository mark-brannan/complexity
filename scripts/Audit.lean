/-
  Usage: lake env lean --run scripts/Audit.lean <library>
  Prints, tab-separated, for the library's own modules:
    module <name>
    theorem <name>            each theorem written in the source
    axiom <name> <axiom>      each axiom a declaration rests on
-/
import Lean
open Lean

def main (args : List String) : IO Unit := do
  let lib := args.head!.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := lib }] {}
  let ctx : Core.Context := { fileName := "", fileMap := default }
  discard <| Core.CoreM.toIO (ctx := ctx) (s := { env }) do
    for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
      unless lib.isPrefixOf mod do continue
      IO.println s!"module\t{mod}"
      for (name, info) in data.constNames.zip data.constants do
        if info.isTheorem && !name.isInternal && (← findDeclarationRanges? name).isSome then
          IO.println s!"theorem\t{name}"
        for ax in ← collectAxioms name do
          IO.println s!"axiom\t{name}\t{ax}"
