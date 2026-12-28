import Erdos404.P11Cover
open Lean in
run_cmd do
  let mods := (← getEnv).header.moduleNames
  let hits := mods.filter fun n => (`Mathlib.MeasureTheory).isPrefixOf n || n == `Mathlib.NumberTheory.Chebyshev
  logInfo m!"{mods.size} modules, flagged {hits.size} {hits.toList.take 4}"
open Erdos404.Eleven
#check lower11
#check lower_all
#check periods
#check level11
#check positive11
#check integer11
#check simultaneous
#check cover11
#check outer_eq
#print budgets
#print survives
#print mass
#print outerMass
#print Erdos404.OddPrimePositiveMeasure.KpMod
