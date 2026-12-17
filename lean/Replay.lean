import Lean.Replay
import Lean.Util.Path

/-! An additional kernel check for the FiniteJulia library.
Run `lake env lean --run lean/Replay.lean` after `lake build`.
The source environment supplies the compiled declarations and dependency
order. The checking environment starts with the external imports only. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- The umbrella imports every proof, including the two preprint modules.
  -- Only imports outside this library may enter the trusted starting environment.
  let full ← importModules #[{module := `FiniteJulia}] {}
  let modules := full.header.moduleNames.filter fun m => Name.isPrefixOf `FiniteJulia m
  let mut external : Array Import := #[]
  let mut extNames : NameSet := {}
  let mut project : Array ModuleData := #[]
  for m in full.header.moduleNames, data in full.header.moduleData do
    if modules.contains m then
      project := project.push data
      for imp in data.imports do
        unless modules.contains imp.module || extNames.contains imp.module do
          external := external.push imp
          extNames := extNames.insert imp.module
  let base ← importModules external {} (trustLevel := 0)
  let mut env := base
  let mut checked := 0
  let mut theorems := 0
  let mut duplicates := 0
  let mut skipped := #[]
  let mut axioms := #[]
  for data in project do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if (env.toKernelEnv.find? ci.name).isSome then
        -- Different modules can generate the same auxiliary equation.
        duplicates := duplicates + 1
      else if ci.isUnsafe || ci.isPartial then
        -- These are also excluded by Lean.Environment.replay.
        skipped := skipped.push ci.name
      else
        if ci matches .axiomInfo _ then axioms := axioms.push ci.name
        if ci matches .thmInfo _ then theorems := theorems + 1
        decls := decls.insert ci.name ci
    -- Preserve the checked kernel environment and reset the elaborator's
    -- local name table. Private names can coincide across module boundaries.
    env := Environment.ofKernelEnv (← env.replay decls).toKernelEnv
    for (n,_) in decls do
      unless (env.toKernelEnv.find? n).isSome do
        throw <| IO.userError s!"Missing declaration after replay {n}"
    checked := checked + decls.size
  IO.println s!"Replayed {checked} declarations including {theorems} theorems from {project.size} modules"
  IO.println s!"Repeated entries {duplicates}, unsafe or partial definitions skipped {skipped}"
  IO.println s!"Project axioms {axioms}"
  for n in [`FiniteJulia.Preprint.geometry, `FiniteJulia.Reconstruction.finite_julia_tetration,
            `FiniteJulia.Reconstruction.identifies_Kneser,
            `FiniteJulia.julia_interval_convergence, `FiniteJulia.finite_julia_interval_convergence,
            `FiniteJulia.finite_julia_neighborhood_convergence, `FiniteJulia.julia_kneser_limits,
            `FiniteJulia.julia_coefficient_convergence, `FiniteJulia.LiftedCharts.uniform_edge_bound,
            `FiniteJulia.TipZoom.vanish, `FiniteJulia.WeldingBranch.exists, `FiniteJulia.WeldSystem.core_unique,
            `FiniteJulia.finite_julia_angular_divergence, `FiniteJulia.compact_estimate, `FiniteJulia.julia_critical_exponential,
            `FiniteJulia.julia_poisson_limsup, `FiniteJulia.julia_angular_obstruction,
            `FiniteJulia.julia_no_pointwise_subsequence, `FiniteJulia.juliaRoot_essSup_angleRate] do
    unless !base.contains n && (env.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"Expected a replayed theorem {n}"
    IO.println s!"Checked {n}"
