import Lean
import Lean.Replay

/-! Read the compiled project, strip it out of the environment, and
check its declarations again against only the external dependencies.
Use "lake env lean --run Replay.lean". -/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let target := (args.headD "Betti").toName
  let expected := (args[1]?.getD "Betti.theoremA").toName
  let env ← importModules #[{ module := target }] {} 0
  let mut defs : Std.HashMap Name ConstantInfo := {}
  let mut imports : NameSet := {}
  let mut modules := 0
  let mut proofs := 0
  let mut skipped := 0
  let mut duplicateProofs := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Betti).isPrefixOf name then
      modules := modules + 1
      for i in data.imports do
        if !( (`Betti).isPrefixOf i.module) then imports := imports.insert i.module
      for c in data.constants do
        if c.isAxiom then throw <| IO.userError s!"Axiom in project: {c.name}"
        if c.isUnsafe || c.isPartial then
          unless c.isPartial && c.name.toString.endsWith "._unsafe_rec" do
            throw <| IO.userError s!"Unexpected declaration excluded from replay: {c.name}"
          IO.println s!"Compiler recursion helper excluded by Lean replay: {c.name}"
          skipped := skipped + 1
        if let some earlier := defs[c.name]? then
          unless earlier.type == c.type && earlier.value? == c.value? do
            throw <| IO.userError s!"Inconsistent declarations: {c.name}"
          if let .thmInfo _ := c then duplicateProofs := duplicateProofs + 1
        else
          if let .thmInfo _ := c then proofs := proofs + 1
        defs := defs.insert c.name c
  IO.println s!"Loaded {modules} project modules with {defs.size} distinct declarations."
  IO.println s!"Distinct theorem declarations: {proofs}. Duplicate theorem entries with identical types and values: {duplicateProofs}."
  let deps ← importModules (imports.toArray.map (fun n => {module := n})) {} 0
  if deps.contains expected then throw <| IO.userError s!"Target present before replay: {expected}"
  if !defs.contains expected then throw <| IO.userError s!"Missing target: {expected}"
  let checked ← Lean.Environment.replay defs deps
  unless checked.contains expected do throw <| IO.userError s!"Missing after replay: {expected}"
  let mut verified := 0
  for (name,c) in defs.toList do
    if c.isUnsafe || c.isPartial then
      if checked.contains name then throw <| IO.userError s!"Helper present in checked environment: {name}"
    else
      unless checked.contains name do throw <| IO.userError s!"Missing after replay: {name}"
      if let .thmInfo _ := c then verified := verified + 1
  unless verified == proofs do throw <| IO.userError "Theorem count changed in replay."
  IO.println s!"Theorems checked without the {skipped} compiler recursion helpers: {verified} of {proofs}."
  IO.println s!"Lean kernel replay passed for {expected}."
