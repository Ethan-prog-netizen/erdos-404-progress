import Erdos404.P3Moment
open Finset
namespace Erdos404.Three
set_option synthInstance.maxSize 3000

def band (i : ℕ) := if i%9=8 then 2 else if i%3=2 then 1 else 0
def base (i : ℕ) := i % (9*3^band i)
def price : ℕ → ℕ
  | 0 => 690
  | 1 => 640
  | 3 => 634
  | 4 => 638
  | 6 => 620
  | 7 => 630
  | 2 => 1014
  | 5 => 1248
  | 11 => 948
  | 14 => 930
  | 20 => 780
  | 23 => 1422
  | 8 => 2520
  | 17 => 3006
  | 26 => 2286
  | 35 => 2052
  | 44 => 2610
  | 53 => 2664
  | 62 => 2124
  | 71 => 2664
  | 80 => 2196
  | _ => 0
def ticket (i : ℕ) := (base i, 81*3^band i, price (base i))
def fee (y : ℕ) := price (base (y%81))
def modulus (y : ℕ) := 81*3^band (y%81)

set_option maxHeartbeats 2000000 in
lemma cases81 (i : Fin 81) :
    ticket i.val = (0,81,690) ∨
    ticket i.val = (1,81,640) ∨
    ticket i.val = (3,81,634) ∨
    ticket i.val = (4,81,638) ∨
    ticket i.val = (6,81,620) ∨
    ticket i.val = (7,81,630) ∨
    ticket i.val = (2,243,1014) ∨
    ticket i.val = (5,243,1248) ∨
    ticket i.val = (11,243,948) ∨
    ticket i.val = (14,243,930) ∨
    ticket i.val = (20,243,780) ∨
    ticket i.val = (23,243,1422) ∨
    ticket i.val = (8,729,2520) ∨
    ticket i.val = (17,729,3006) ∨
    ticket i.val = (26,729,2286) ∨
    ticket i.val = (35,729,2052) ∨
    ticket i.val = (44,729,2610) ∨
    ticket i.val = (53,729,2664) ∨
    ticket i.val = (62,729,2124) ∨
    ticket i.val = (71,729,2664) ∨
    ticket i.val = (80,729,2196) := by
  revert i
  decide +kernel

lemma raw (i : Fin 81) :
    cost (9*(ticket i.val).1) (ticket i.val).2.1 = (ticket i.val).2.2 * 81 := by
  rcases cases81 i with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact table0_0
  · rw [e]; exact table0_1
  · rw [e]; exact table0_3
  · rw [e]; exact table0_4
  · rw [e]; exact table0_6
  · rw [e]; exact table0_7
  · rw [e]; exact table1_2
  · rw [e]; exact table1_5
  · rw [e]; exact table1_11
  · rw [e]; exact table1_14
  · rw [e]; exact table1_20
  · rw [e]; exact table1_23
  · rw [e]; exact table2_8
  · rw [e]; exact table2_17
  · rw [e]; exact table2_26
  · rw [e]; exact table2_35
  · rw [e]; exact table2_44
  · rw [e]; exact table2_53
  · rw [e]; exact table2_62
  · rw [e]; exact table2_71
  · rw [e]; exact table2_80

theorem lookup (y : ℕ) : cost (9*y) (modulus y) = fee y * 81 := by
  let i : Fin 81 := ⟨y%81, Nat.mod_lt _ (by decide)⟩
  have e : 9*y ≡ 9*base (y%81) [MOD modulus y] := by
    unfold base modulus band
    split_ifs <;> norm_num [Nat.ModEq] <;> omega
  change modulus y * pairs (triples (9*y) (modulus y)) = _
  rw [triples_congr e]
  exact raw i

lemma period_check :
    (List.ofFn (fun i : Fin 81 => fee i.val)).prod = cycleNumerator := by decide +kernel

lemma price_min (y : ℕ) : 576 ≤ fee y := by
  have h : ∀ i : Fin 81, 576 ≤ price (base i.val) := by decide +kernel
  exact h ⟨y%81,Nat.mod_lt _ (by decide)⟩
