import Erdos404.ConcreteSurvival
open Lean in
run_cmd do
  let mods := (← getEnv).header.moduleNames
  let hits := mods.filter fun n => (`Mathlib.MeasureTheory).isPrefixOf n || n == `Mathlib.NumberTheory.Chebyshev
  logInfo m!"{mods.size} modules, flagged {hits.size} {hits.toList.take 4}"
