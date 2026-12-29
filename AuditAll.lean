import Spectral
import Lean.Util.CollectAxioms

/-! Visit all constants contributed by imported project modules with the
same dependency collector used by Lean's individual axiom reports. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  let mut theorems := 0
  for m in env.header.modules, data in env.header.moduleData do
    if (`Spectral).isPrefixOf m.module then
      modules := modules.push m.module
      for c in data.constants do
        unless (env.checked.get.find? c.name).isSome do
          throwError "Missing kernel declaration {c.name}"
        names := names.push c.name
        if wasOriginallyTheorem env c.name then theorems := theorems + 1
  if theorems == 0 then throwError "No project theorems found"
  let traversal : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := (traversal.run env).run {}
  let axioms := state.axioms.qsort Name.lt
  for ax in axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "Nonstandard axiom {ax}"
  for m in modules do
    logInfo m!"Checked module {m}"
  logInfo m!"{modules.size} modules, {names.size} constants, {theorems} theorem declarations"
  logInfo m!"Transitive axiom set {axioms.toList}"
