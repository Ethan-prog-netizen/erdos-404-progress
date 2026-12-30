import Erdos404.P7Bad
open Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Seven
noncomputable section
attribute [local instance] prime7

lemma inverse_squares (M : ℕ) :
    ∑ i ∈ Icc 1 M, 1/(i:ℝ)^2 ≤ 2-1/(M:ℝ) := by
  induction M with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos _)]
    by_cases h : n=0
    · subst n;norm_num
    have hn : 0 < (n:ℝ) := by positivity
    push_cast
    have ht : 1/((n:ℝ)+1)^2 ≤ 1/n - 1/(n+1:ℝ) := by
      field_simp
      linarith
    linarith

lemma sum_loss (M : ℕ) :
    ∑ i ∈ Icc 1 M, 1/(4:ℝ)^save7 i ≤ 11/24 := by
  have a (i : ℕ) (hi : i ∈ Icc 1 M) :
      1/(4:ℝ)^save7 i ≤ (1/4:ℝ)^i+(1/16:ℝ)*(1/(i:ℝ)^2) := by
    unfold save7
    rcases le_total i (scale i+2) with h|h
    · rw [min_eq_left h,one_div_pow]; exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have il := (mem_Icc.mp hi).1
    have e : (i:ℝ) ≤ 2^scale i := by exact_mod_cast scale_bound i
    rw [pow_add,show (4:ℝ)^scale i=((2:ℝ)^scale i)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num]
    have ii : (0:ℝ) < i := by positivity
    field_simp
    nlinarith
  refine (sum_le_sum a).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have b : ∑ i ∈ Icc 1 M, (1/4:ℝ)^i ≤ 1/3 := by
    have c : (∑ i ∈ range (M+1), (1/4:ℝ)^i) = 1 + ∑ i ∈ Icc 1 M, (1/4:ℝ)^i := by
      rw [← add_sum_erase _ _ (mem_range.mpr (Nat.zero_lt_succ M) : 0 ∈ range (M+1)),pow_zero,
        show (range (M+1)).erase 0 = Icc 1 M by ext i;simp only [mem_erase,mem_range,mem_Icc];omega]
    rw [geom_sum_eq (by norm_num : (1:ℝ)/4 ≠ 1)] at c
    have := congrArg (fun x : ℝ => x*(1/4-1)) c
    rw [div_mul_cancel₀ _ (by norm_num : (1:ℝ)/4-1 ≠ 0)] at this
    linarith [show 0 ≤ (1/4:ℝ)^(M+1) by positivity]
  linarith [inverse_squares M,show (0:ℝ) ≤ 1/M by positivity]

variable (U : Words 7 29) (D : Dig 7)
lemma bad_mass (hd : ∀ i j, Disjoint (U.word i) (D.word j)) {M i : ℕ}
    (il : 1 ≤ i) (hi : i ≤ M) :
    ∑ w ∈ badSet M i, rho U D M w ≤ (7:ℝ)^M * (1/4^save7 i) := by
  have h : (∑ w ∈ badSet M i, ((fibre U D M w).card:ℝ)) ≤ (29:ℝ)^M * 4^(M-save7 i) := by
    exact_mod_cast bad_card U D hd il hi
  unfold rho
  rw [← mul_sum,← mul_sum]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)).trans ?_
  have e : (4:ℝ)^(M-save7 i)*4^save7 i = 4^M := by
    rw [← pow_add,Nat.sub_add_cancel (by unfold save7;omega)]
  field_simp
  exact le_of_eq e
end
end Erdos404.Seven
#print axioms Erdos404.Seven.inverse_squares
#print axioms Erdos404.Seven.sum_loss
#print axioms Erdos404.Seven.bad_mass
