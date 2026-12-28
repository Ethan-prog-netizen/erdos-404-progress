import Erdos404.P13Cover
open Lean in
run_cmd do
  let mods := (← getEnv).header.moduleNames
  let hits := mods.filter fun n => (`Mathlib.MeasureTheory).isPrefixOf n || n == `Mathlib.NumberTheory.Chebyshev
  logInfo m!"{mods.size} modules, flagged {hits.size} {hits.toList.take 4}"
open Erdos404.Thirteen
#check level13
#check positive13
#check integer13
#check simultaneous
#check cover13
#check outer_eq
#print budgets
#print survives
#print mass
#print outerMass
#print Erdos404.OddPrimePositiveMeasure.KpMod
