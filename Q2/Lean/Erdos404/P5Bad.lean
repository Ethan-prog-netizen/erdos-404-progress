import Erdos404.P5Distribution
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset
namespace Erdos404.Five
noncomputable section
attribute [local instance] prime5

def scale (i : ℕ) := Nat.log 2 (i-1)+1
def good (w M : ℕ) := ∀ i ∈ Icc 1 M, rowJump 5 w i ≤ 2*scale i+5
def cap5 (i : ℕ) := 2*scale i+5
def save5 (i : ℕ) := min i (scale i+2)

lemma scale_bound (i : ℕ) : i ≤ 2^scale i := by
  unfold scale
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (i-1)
  omega

lemma before_jump {w i j : ℕ} (bad : 5^cap5 i ∣ w+i) (hj : j < save5 i) :
    rowVal 5 w j < 2*scale i+4 := by
  let n := scale i
  have hi := scale_bound i
  unfold save5 at hj
  have hpow : 2^n ≤ 5^(n/2+1) := by
    calc
      _ ≤ (2:ℕ)^(2*(n/2+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  have hc : Caps 5 w j (n/2+1) := by
    intro a ha
    obtain ⟨l,u⟩ := mem_Icc.mp ha
    have hn : ¬ 5^(n/2+1) ∣ w+a := by
      intro d
      have e : 5^(n/2+1) ∣ w+i := dvd_trans (pow_dvd_pow _ (by unfold cap5;unfold n;omega)) bad
      have hd := Nat.le_of_dvd (by omega : 0 < w+i-(w+a)) (Nat.dvd_sub e d)
      unfold n at *
      omega
    rw [padicValNat_dvd_iff_le (by omega : w+a ≠ 0)] at hn
    unfold rowJump;omega
  have := valUpper hc le_rfl
  unfold n at *
  omega


def badSet (M i : ℕ) := (range (5^M)).filter fun w => 5^cap5 i ∣ w+i
lemma bad_mass {M i : ℕ} (il : 1 ≤ i) (hi : i ≤ M) :
    ∑ w ∈ badSet M i, rho M M w ≤ (5:ℝ)^M * (1/5^save5 i) := by
  by_cases hn : (badSet M i).Nonempty
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨hw',bw⟩ := mem_filter.mp ha
    have hM : cap5 i ≤ M := by
      by_contra! h
      have u := Nat.le_of_dvd (by omega : 0 < a+i) bw
      have l := Nat.lt_two_pow_self (n:=M)
      have l' : 2^M ≤ 5^M := Nat.pow_le_pow_left (by decide) _
      have q := Nat.pow_le_pow_right (by decide : 0 < 5) h
      rw [pow_succ] at q
      rw [mem_range] at hw'
      omega
    rw [root_sum M M (badSet M i) (filter_subset _ _)]
    have hs : (univ.filter fun d : Draw M => (root d M).val ∈ badSet M i) ⊆
        fibre M (cap5 i) a := by
      intro d hd
      have bv := (mem_filter.mp (mem_filter.mp hd).2).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have h := dvd_trans (pow_dvd_pow (5:ℤ) hM) (root_spec d M)
      apply (dvd_sub_left h).mp
      rw [isometry]
      have e : (5:ℤ)^cap5 i ∣ (a:ℤ)+i := by exact_mod_cast bw
      have g : (5:ℤ)^cap5 i ∣ ((root d M).val:ℤ)+i := by exact_mod_cast bv
      simpa using dvd_sub e g
    have h := coarse (M:=M) (k:=2*scale i+4) (by unfold save5;omega : save5 i ≤ M)
      (fun j hj => before_jump bw hj)
    change rho M (cap5 i) a ≤ (5:ℝ)^cap5 i / 5^save5 i at h
    unfold rho at h
    have c : ((univ.filter fun d : Draw M => (root d M).val ∈ badSet M i).card:ℝ) ≤
        (fibre M (cap5 i) a).card := by exact_mod_cast card_le_card hs
    refine (mul_le_mul_of_nonneg_left c (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,mul_div_assoc,show (5:ℝ)^cap5 i / 5^save5 i = 5^cap5 i*(1/5^save5 i:ℝ) by ring] at h
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<5^cap5 i)).mp h)
      (by positivity)
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
  positivity
end
end Erdos404.Five
#print axioms Erdos404.Five.scale_bound
#print axioms Erdos404.Five.before_jump
#print axioms Erdos404.Five.bad_mass
