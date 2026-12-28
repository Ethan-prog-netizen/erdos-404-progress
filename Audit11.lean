import Erdos404.P11Mixed
open Lean in
run_cmd do
  let mods := (← getEnv).header.moduleNames
  let hits := mods.filter fun n => (`Mathlib.MeasureTheory).isPrefixOf n || n == `Mathlib.NumberTheory.Chebyshev
  logInfo m!"{mods.size} modules, flagged {hits.size} {hits.toList.take 4}"
open Erdos404.Eleven
#check split11
#check partner_bound
#check fixed_class
#check mixed_bound
#check long_margin
#check Erdos404.Thirteen.J_tail_per_w_bound
