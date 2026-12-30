import Erdos404.P3Bad
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

lemma save_lower {i : ℕ} (hi : 3 ≤ i) : 4*i*(i-1) ≤ 3^save3 i := by
  have a : 4*i*(i-1) ≤ 3^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ,Nat.add_sub_cancel]
      have h : j+1 ≤ 3*(j-1) := by omega
      calc
        _ = 4*j*(j+1) := by ring
        _ ≤ 4*j*(3*(j-1)) := Nat.mul_le_mul_left _ h
        _ = 4*j*(j-1)*3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  let n := scale i
  have e : i^2 ≤ 3^(n+(n+2)/3) := by
    refine (Nat.pow_le_pow_left (scale_bound i) 2).trans ?_
    change (2^n)^2 ≤ _
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [← pow_mul,← pow_mul,← pow_mul,show n*(2*3)=6*n by ring,pow_mul]
    refine (Nat.pow_le_pow_left (by decide : 2^6 ≤ 3^4) n).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold save3
  change _ ≤ 3^min i (n+(n+2)/3+2)
  rcases le_total i (n+(n+2)/3+2) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h,pow_add]
  calc
    _ ≤ 4*i*i := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 4*i^2 := by ring
    _ ≤ _ := by omega

lemma sum_loss {M : ℕ} (hm : 2 ≤ M) :
    ∑ i ∈ Icc 3 M, 1/(3:ℝ)^save3 i ≤ 1/8-1/(4*M) := by
  induction M,hm using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [sum_Icc_succ_top (by omega : 3 ≤ j+1)]
    have e := save_lower (by omega : 3 ≤ j+1)
    rw [Nat.add_sub_cancel] at e
    have hl : (4:ℝ)*(j+1)*j ≤ 3^save3 (j+1) := by exact_mod_cast e
    have hp : (0:ℝ) < j := by positivity
    have a : 1/(3:ℝ)^save3 (j+1) ≤ 1/(4*j:ℝ)-1/(4*(j+1):ℝ) := by
      refine (one_div_le_one_div_of_le (by positivity) hl).trans ?_
      exact le_of_eq (by field_simp;ring)
    push_cast
    linarith

lemma digit_of_pos {M w : ℕ} (hm : 2 ≤ M) (hp : 0 < rho M M w) :
    (w:ℤ) ≡ 6 [ZMOD 9] := by
  have h : (fibre M M w).Nonempty := by
    by_contra hn
    simp [rho_fibre,not_nonempty_iff_eq_empty.mp hn] at hp
  obtain ⟨d,hd⟩ := h
  exact root_digit (dvd_trans (pow_dvd_pow (3:ℤ) (by omega : 2 ≤ M)) (mem_filter.mp hd).2)

open Classical in
def safe (M : ℕ) := (range (3^M)).filter fun w => regular w M

theorem retention3 {M : ℕ} (hm : 2 ≤ M) :
    (7/8:ℝ)*3^M ≤ ∑ w ∈ safe M, rho M M w := by
  classical
  let C (w i : ℕ) := if 3^cap3 i ∣ w+i then rho M M w else 0
  have cost (w : ℕ) : rho M M w ≤ (if regular w M then rho M M w else 0) +
      ∑ i ∈ Icc 3 M, C w i := by
    have cp (i) (_ : i ∈ Icc 3 M) : 0 ≤ C w i := by unfold C;split;exact rho_nonneg _ _ _;exact le_rfl
    split
    · exact le_add_of_nonneg_right (sum_nonneg cp)
    next h =>
      rw [zero_add]
      by_cases hp : 0 < rho M M w
      · have hw := digit_of_pos (by omega) hp
        rw [Int.modEq_iff_dvd] at hw
        unfold regular at h
        push Not at h
        obtain ⟨i,hi,h⟩ := h
        obtain ⟨il,iu⟩ := mem_Icc.mp hi
        have d : 3^cap3 i ∣ w+i := by
          rw [padicValNat_dvd_iff_le (by omega : w+i ≠ 0)]
          unfold rowJump at h
          unfold cap3;omega
        have h3 := dvd_trans (dvd_pow_self 3 (by unfold cap3;omega : cap3 i ≠ 0)) d
        have q := single_le_sum cp (mem_Icc.mpr ⟨(by omega : 3 ≤ i),iu⟩)
        simpa only [C,if_pos d] using q
      exact (le_of_not_gt hp).trans (sum_nonneg cp)
  have total := sum_le_sum (s:=range (3^M)) (fun w _ => cost w)
  rw [total_rho,sum_add_distrib,← sum_filter,sum_comm (s:=range (3^M))] at total
  have each (i : ℕ) (hi : i ∈ Icc 3 M) :
      ∑ w ∈ range (3^M), C w i ≤ (3:ℝ)^M * (1/3^save3 i) := by
    unfold C
    rw [← sum_filter]
    exact bad_mass (by have := (mem_Icc.mp hi).1;omega) (mem_Icc.mp hi).2
  have b := sum_le_sum each
  rw [← mul_sum] at b
  have h := b.trans (mul_le_mul_of_nonneg_left ((sum_loss hm).trans
    (sub_le_self _ (by positivity))) (by positivity))
  unfold safe
  linarith only [total,h]
end
end Erdos404.Three
#print axioms Erdos404.Three.save_lower
#print axioms Erdos404.Three.sum_loss
#print axioms Erdos404.Three.digit_of_pos
#print axioms Erdos404.Three.retention3
