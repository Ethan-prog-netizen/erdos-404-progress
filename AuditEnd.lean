import Erdos404.CylinderCover
open Lean in
run_cmd do
  let mods := (← getEnv).header.moduleNames
  let hits := mods.filter fun n => (`Mathlib.MeasureTheory).isPrefixOf n || n == `Mathlib.NumberTheory.Chebyshev
  logInfo m!"{mods.size} modules, flagged {hits.size} {hits.toList.take 4}"
open Erdos404.Survive
#check level17
#check level19
#check positive17
#check positive19
#check integer17
#check integer19
#check simultaneous
#check cover17
#check cover19
#check outer_eq
#print budgets
#print survives
#print mass
#print outerMass
#print Erdos404.OddPrimePositiveMeasure.KpMod
