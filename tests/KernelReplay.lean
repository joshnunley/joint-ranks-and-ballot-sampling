import Lean.Replay
open Lean

/- Group replay after compilation. All project files are traditional
single-part modules. The external Lean and Mathlib binaries remain trusted.
The compiler helpers below are excluded by Lean's standard replay.
They are copies used for running recursive functions. The logical
definitions and every requested theorem are checked. -/
def excluded : List Name := [
  `JointRanks.backward._unsafe_rec,
  `JointRanks.score._unsafe_rec,
  `JointRanks.exactBack._unsafe_rec,
  `JointRanks.wave._unsafe_rec,
  `JointRanks.Plan.legal._unsafe_rec,
  `JointRanks.Plan.run._unsafe_rec,
  `JointRanks.weights._unsafe_rec,
  `JointRanks.prefixCost._unsafe_rec,
  `JointRanks.play._unsafe_rec,
  `JointRanks.sampleValue._unsafe_rec,
  `JointRanks.accumulated._unsafe_rec,
  `JointRanks.draws._unsafe_rec,
  `JointRanks.Reading.Tree.fixed._unsafe_rec,
  `JointRanks.Reading.Tree.run._unsafe_rec,
  `JointRanks.Reading.Tree.legal._unsafe_rec,
  `JointRanks.Reading.script._unsafe_rec,
  `JointRanks.Rare.trace._unsafe_rec,
  `JointRanks.Rare.fold._unsafe_rec,
  `JointRanks.Reading.Tree.widen._unsafe_rec,
  `JointRanks.Rankings.climb._unsafe_rec,
  `JointRanks.Degree.turn._unsafe_rec,
  `JointRanks.climb._unsafe_rec,
  `JointRanks.Degree.grow._unsafe_rec,
  `JointRanks.Rare.leaf._unsafe_rec,
  `JointRanks.Stationary.denom._unsafe_rec,
  `JointRanks.tally._unsafe_rec]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := (args.takeWhile (· != "CHECK")).map (·.toName)
  let reports := (args.drop (modules.length+1)).map (·.toName)
  if modules.isEmpty || reports.isEmpty then throw (IO.userError "Expected modules CHECK names")
  let mut deps : Array Import := #[]
  let mut group : Std.HashMap Name ConstantInfo := {}
  for mod in modules do
    let file ← findOLean mod
    let parts ← readModuleDataParts #[file]
    let some (header,_) := parts[0]? | throw (IO.userError "empty olean")
    for dep in header.imports do
      if !modules.contains dep.module && !(deps.any (·.module == dep.module)) then
        if dep.module.getRoot != `Mathlib && dep.module.getRoot != `Init then
          throw (IO.userError s!"unexpected external import {dep.module}")
        deps := deps.push dep
    for item in header.constants do
      if let .axiomInfo _ := item then
        throw (IO.userError s!"local axiom {item.name}")
      if (item.isUnsafe || item.isPartial) && !excluded.contains item.name then
        throw (IO.userError s!"unexpected filtered declaration {item.name}")
      group := group.insert item.name item
  let skipped := group.toList.countP (fun pair => pair.2.isUnsafe || pair.2.isPartial)
  if skipped != excluded.length then throw (IO.userError "check compiler-generated helpers")
  IO.println s!"{modules.length} local modules, {deps.size} distinct direct external imports"
  IO.println s!"{group.size} local constants before filtering, {skipped} generated helpers"
  for n in excluded do IO.println s!"filtered {n}"
  let env ← Lean.importModules deps {}
  let rebuilt ← env.replay group
  for name in reports do
    if !group.contains name || (env.toKernelEnv.find? name).isSome ||
        (rebuilt.toKernelEnv.find? name).isNone then
      throw (IO.userError s!"missing fresh declaration {name}")
  IO.println s!"{reports.length} named reports found in the new kernel environment"
  IO.println "group replay passed"
