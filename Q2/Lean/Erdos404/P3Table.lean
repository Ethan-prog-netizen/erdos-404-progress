import Erdos404.P3Words
namespace Erdos404.Three

def row (x : ℕ) : List ℕ :=
  [0,1+(x+1)*(x+2),1,x+1,x+2,(x+1)*(x+2)]
def next (x : ℕ) := (x+1)*(x+2)*(x+3)
def triples (x q : ℕ) :=
  (row x).flatMap fun a => (row (x+3)).flatMap fun b =>
    (row (x+6)).map fun c => (a+next x*(b+next (x+3)*c))%q
def cost (x q : ℕ) :=
  let l := triples x q
  q * (l.map fun a => l.count a).sum
def factors0 : List ℕ := [690, 640, 634, 638, 620, 630]
theorem table0_0 : cost 0 81 = 690*81 := by decide +kernel
theorem table0_1 : cost 9 81 = 640*81 := by decide +kernel
theorem table0_3 : cost 27 81 = 634*81 := by decide +kernel
theorem table0_4 : cost 36 81 = 638*81 := by decide +kernel
theorem table0_6 : cost 54 81 = 620*81 := by decide +kernel
theorem table0_7 : cost 63 81 = 630*81 := by decide +kernel
def factors1 : List ℕ := [1014, 1248, 948, 930, 780, 1422]
theorem table1_2 : cost 18 243 = 1014*81 := by decide +kernel
theorem table1_5 : cost 45 243 = 1248*81 := by decide +kernel
theorem table1_11 : cost 99 243 = 948*81 := by decide +kernel
theorem table1_14 : cost 126 243 = 930*81 := by decide +kernel
theorem table1_20 : cost 180 243 = 780*81 := by decide +kernel
theorem table1_23 : cost 207 243 = 1422*81 := by decide +kernel
def factors2 : List ℕ := [2520, 3006, 2286, 2052, 2610, 2664, 2124, 2664, 2196]
theorem table2_8 : cost 72 729 = 2520*81 := by decide +kernel
theorem table2_17 : cost 153 729 = 3006*81 := by decide +kernel
theorem table2_26 : cost 234 729 = 2286*81 := by decide +kernel
theorem table2_35 : cost 315 729 = 2052*81 := by decide +kernel
theorem table2_44 : cost 396 729 = 2610*81 := by decide +kernel
theorem table2_53 : cost 477 729 = 2664*81 := by decide +kernel
theorem table2_62 : cost 558 729 = 2124*81 := by decide +kernel
theorem table2_71 : cost 639 729 = 2664*81 := by decide +kernel
theorem table2_80 : cost 720 729 = 2196*81 := by decide +kernel

def cycleNumerator := factors0.prod^9 * factors1.prod^3 * factors2.prod
theorem cycle_bound : cycleNumerator^5 < 3^134 * (576^81)^5 := by decide +kernel
end Erdos404.Three
#print axioms Erdos404.Three.table0_0
#print axioms Erdos404.Three.table0_1
#print axioms Erdos404.Three.table0_3
#print axioms Erdos404.Three.table0_4
#print axioms Erdos404.Three.table0_6
#print axioms Erdos404.Three.table0_7
#print axioms Erdos404.Three.table1_2
#print axioms Erdos404.Three.table1_5
#print axioms Erdos404.Three.table1_11
#print axioms Erdos404.Three.table1_14
#print axioms Erdos404.Three.table1_20
#print axioms Erdos404.Three.table1_23
#print axioms Erdos404.Three.table2_8
#print axioms Erdos404.Three.table2_17
#print axioms Erdos404.Three.table2_26
#print axioms Erdos404.Three.table2_35
#print axioms Erdos404.Three.table2_44
#print axioms Erdos404.Three.table2_53
#print axioms Erdos404.Three.table2_62
#print axioms Erdos404.Three.table2_71
#print axioms Erdos404.Three.table2_80
#print axioms Erdos404.Three.cycle_bound
