import Erdos404.P7Decay
open Lean in
run_cmd do
  let mods := (← getEnv).header.moduleNames
  let hits := mods.filter fun n => (`Mathlib.MeasureTheory).isPrefixOf n || n == `Mathlib.NumberTheory.Chebyshev
  logInfo m!"{mods.size} modules, flagged {hits.size} {hits.toList.take 4}"
#check Erdos404.Seven.split7
#check Erdos404.Seven.pair7
#check Erdos404.Seven.root_unique
#check Erdos404.Seven.isometry
#check Erdos404.Seven.unit_mod
#check Erdos404.Seven.normalize
#check Erdos404.Seven.collision
#check Erdos404.Seven.prefix_step
#check Erdos404.Seven.iterateJ
#check Erdos404.Seven.partner_bound
#check Erdos404.Seven.decay7
#print Erdos404.Seven.mixed
#print Erdos404.Seven.equation
#print Erdos404.Eleven.Caps
