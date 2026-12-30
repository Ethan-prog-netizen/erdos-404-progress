import Erdos404.P7Probability
import Erdos404.P11Cover
open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Seven
noncomputable section
attribute [local instance] prime7

theorem retention7 (U : Words 7 29) (D : Dig 7)
    (hd : ∀ i j, Disjoint (U.word i) (D.word j)) : Retention U D := by
  classical
  intro M _
  let G := (range (7^M)).filter fun w => good w M
  refine ⟨G,filter_subset _ _,fun w hw => (mem_filter.mp hw).2,?_⟩
  have pos (w) : 0 ≤ rho U D M w := by unfold rho;positivity
  let C (w i : ℕ) := if 7^cap7 i ∣ w+i then rho U D M w else 0
  have cost (w : ℕ) : rho U D M w ≤ (if good w M then rho U D M w else 0) +
      ∑ i ∈ Icc 1 M, C w i := by
    have cp (i) (_ : i ∈ Icc 1 M) : 0 ≤ C w i := by unfold C;split;exact pos w;exact le_rfl
    split
    · exact le_add_of_nonneg_right (sum_nonneg cp)
    next h =>
      unfold good at h
      push Not at h
      obtain ⟨i,hi,h⟩ := h
      have il := (mem_Icc.mp hi).1
      have d : 7^cap7 i ∣ w+i := by
        rw [padicValNat_dvd_iff_le (by omega : w+i ≠ 0)]
        unfold rowJump at h
        unfold cap7;omega
      rw [zero_add]
      have q := single_le_sum cp hi
      simpa only [C,if_pos d] using q
  have total := sum_le_sum (s:=range (7^M)) (fun w _ => cost w)
  rw [total_rho U D hd,sum_add_distrib,← sum_filter,sum_comm (s:=range (7^M))] at total
  have each (i : ℕ) (hi : i ∈ Icc 1 M) :
      ∑ w ∈ range (7^M), C w i ≤ (7:ℝ)^M * (1/4^save7 i) := by
    unfold C
    rw [← sum_filter]
    exact bad_mass U D hd (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have b := sum_le_sum each
  rw [← mul_sum] at b
  have h := b.trans (mul_le_mul_of_nonneg_left (sum_loss M) (by positivity))
  unfold G
  linarith only [total,h]

theorem level7 (m : ℕ) :
    lower7 40999 ≤ ((KpMod 7 m).card:ℝ)/(7:ℝ)^m := by
  obtain ⟨U,D,hd⟩ := pair7
  exact level_of_retention U D hd (retention7 U D hd) le_rfl m

theorem positive7 : 0 < Erdos404.Eleven.mass 7 := by
  have h : lower7 40999 ≤ Erdos404.Eleven.mass 7 := le_ciInf level7
  exact lt_of_lt_of_le (by unfold lower7; positivity) h

theorem cover7 : lower7 40999 ≤ Erdos404.Eleven.outerMass 7 := by
  rw [Erdos404.Eleven.outer_eq]
  exact le_ciInf level7

open Classical in
theorem integer7 {Y : ℕ} (hy : 1 ≤ Y) :
    lower7 40999 / 2 ≤ (((Icc 1 Y).filter fun a =>
      HasFactSumDiv 7 a (padicValNat 7 a.factorial + Nat.log 7 Y)).card : ℝ) / Y := by
  obtain ⟨U,D,hd⟩ := pair7
  exact integer_of_retention U D hd (retention7 U D hd) le_rfl hy
end
end Erdos404.Seven
#print axioms Erdos404.Seven.retention7
#print axioms Erdos404.Seven.level7
#print axioms Erdos404.Seven.positive7
#print axioms Erdos404.Seven.cover7
#print axioms Erdos404.Seven.integer7
