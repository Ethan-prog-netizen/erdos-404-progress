import Erdos404.P3Distribution
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

def scale (i : ℕ) := Nat.log 2 (i-1)+1
def regular (w M : ℕ) := ∀ i ∈ Icc 1 M, rowJump 3 w i ≤ 3*scale i+8
def cap3 (i : ℕ) := 3*scale i+8
def save3 (i : ℕ) := min i (scale i+(scale i+2)/3+2)

lemma scale_bound (i : ℕ) : i ≤ 2^scale i := by
  unfold scale
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (i-1)
  omega

lemma before_jump {w i j : ℕ} (bad : 3^cap3 i ∣ w+i) (hj : j < save3 i) :
    rowVal 3 w j < 3*scale i+6 := by
  let n := scale i
  have hi := scale_bound i
  unfold save3 at hj
  have hpow : 2^n ≤ 3^(n+1) := by
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : Caps 3 w j (n+1) := by
    intro a ha
    obtain ⟨l,u⟩ := mem_Icc.mp ha
    have hn : ¬ 3^(n+1) ∣ w+a := by
      intro d
      have e : 3^(n+1) ∣ w+i := dvd_trans (pow_dvd_pow _ (by unfold cap3;unfold n;omega)) bad
      have hd := Nat.le_of_dvd (by omega : 0 < w+i-(w+a)) (Nat.dvd_sub e d)
      unfold n at *
      omega
    rw [padicValNat_dvd_iff_le (by omega : w+a ≠ 0)] at hn
    unfold rowJump;omega
  have := valUpper hc le_rfl
  unfold n at *
  omega


def badSet (M i : ℕ) := (range (3^M)).filter fun w => 3^cap3 i ∣ w+i
lemma bad_mass {M i : ℕ} (il : 1 ≤ i) (hi : i ≤ M) :
    ∑ w ∈ badSet M i, rho M M w ≤ (3:ℝ)^M * (1/3^save3 i) := by
  by_cases hn : (badSet M i).Nonempty
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨hw',bw⟩ := mem_filter.mp ha
    have hM : cap3 i ≤ M := by
      by_contra! h
      have u := Nat.le_of_dvd (by omega : 0 < a+i) bw
      have l := Nat.lt_two_pow_self (n:=M)
      have l' : 2^M ≤ 3^M := Nat.pow_le_pow_left (by decide) _
      have q := Nat.pow_le_pow_right (by decide : 0 < 3) h
      rw [pow_succ] at q
      rw [mem_range] at hw'
      omega
    rw [root_sum M M (badSet M i) (filter_subset _ _)]
    have hs : (univ.filter fun d : Draw M => (root d M).val ∈ badSet M i) ⊆
        fibre M (cap3 i) a := by
      intro d hd
      have bv := (mem_filter.mp (mem_filter.mp hd).2).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have h := dvd_trans (pow_dvd_pow (3:ℤ) hM) (root_spec d M)
      apply (dvd_sub_left h).mp
      rw [isometry]
      have e : (3:ℤ)^cap3 i ∣ (a:ℤ)+i := by exact_mod_cast bw
      have g : (3:ℤ)^cap3 i ∣ ((root d M).val:ℤ)+i := by exact_mod_cast bv
      simpa using dvd_sub e g
    have h := coarse (M:=M) (k:=3*scale i+6) (by unfold save3;omega : save3 i ≤ M)
      (fun j hj => before_jump bw hj)
    change rho M (cap3 i) a ≤ (3:ℝ)^cap3 i / 3^save3 i at h
    rw [rho_fibre] at h
    have c : ((univ.filter fun d : Draw M => (root d M).val ∈ badSet M i).card:ℝ) ≤
        (fibre M (cap3 i) a).card := by exact_mod_cast card_le_card hs
    refine (mul_le_mul_of_nonneg_left c (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,mul_div_assoc,show (3:ℝ)^cap3 i / 3^save3 i = 3^cap3 i*(1/3^save3 i:ℝ) by ring] at h
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<3^cap3 i)).mp h)
      (by positivity)
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
  positivity
end
end Erdos404.Three
#print axioms Erdos404.Three.scale_bound
#print axioms Erdos404.Three.before_jump
#print axioms Erdos404.Three.bad_mass
