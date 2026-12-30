import Erdos404.P3Average

open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

def reserve (i : ℕ) : ℝ := (10000-(i%5000:ℕ):ℝ)/3^(i/5000)
lemma reserve_step (i : ℕ) : rate (i+1)+reserve (i+1) ≤ reserve i := by
  unfold rate reserve
  by_cases h : i%5000=4999
  · rw [show (i+1)/5000=i/5000+1 by omega,show (i+1)%5000=0 by omega,h,pow_succ]
    push_cast
    field_simp
    norm_num
  rw [show (i+1)/5000=i/5000 by omega,show (i+1)%5000=i%5000+1 by omega]
  push_cast
  exact le_of_eq (by ring)

lemma summable_rate {K : ℕ} (hk : 2147483648 ≤ K) (M : ℕ) :
    ∑ i ∈ Icc (K+1) M, rate i ≤ 1/4 := by
  by_cases h : K ≤ M
  · have e : ∑ i ∈ Icc (K+1) M, rate i + reserve M ≤ reserve K := by
      induction M,h using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        rw [sum_Icc_succ_top (by omega : K+1 ≤ j+1)]
        linarith only [reserve_step j,ih]
    have hp : 0 ≤ reserve M := by
      have t : ((M%5000:ℕ):ℝ) ≤ 10000 := by exact_mod_cast (by omega : M%5000 ≤ 10000)
      exact div_nonneg (sub_nonneg.mpr t) (by positivity)
    have hu : reserve K ≤ 1/4 := by
      have t := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : 10 ≤ K/5000)
      unfold reserve
      rw [div_le_iff₀ (by positivity)]
      have n : (0:ℝ) ≤ (K%5000:ℕ) := by positivity
      linarith
    linarith
  rw [Icc_eq_empty_of_lt (by omega : M < K+1),sum_empty]
  norm_num

lemma telescope {M K : ℕ} (hk : 2147483648 ≤ K) (hm : K ≤ M) :
    (5/8:ℝ)*3^M ≤ (support M).card * (3:ℝ)^K := by
  have a (w) (j : ℕ) (hj : K ≤ j) : rho M j w ≤ 3^K + ∑ i ∈ Icc (K+1) j, Δ M i w := by
    induction j,hj using Nat.le_induction with
    | base => simpa using rho_max M K w
    | succ i hi ih =>
      rw [sum_Icc_succ_top (by omega : K+1 ≤ i+1)]
      have d : rho M (i+1) w - rho M i w ≤ Δ M (i+1) w := le_abs_self _
      linarith
  have t := sum_le_sum (s:=support M) (fun w _ => a w M hm)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm (s:=support M)] at t
  have b := sum_le_sum (s:=Icc (K+1) M) (fun k h' =>
    average (mem_Icc.mp h').2 (by have := (mem_Icc.mp h').1;omega))
  rw [← sum_mul] at b
  have g := summable_rate hk M
  have mass : (7/8:ℝ)*3^M ≤ ∑ w ∈ support M, rho M M w := by
    refine (retention3 (by omega : 2 ≤ M)).trans ?_
    unfold support
    rw [sum_filter]
    exact sum_le_sum fun i _ => by split <;> simp_all only [le_refl,not_lt]
  linarith only [mass,t,b.trans (mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ 3^M))]

def lower3 (K : ℕ) : ℝ := (5/8:ℝ)/3^(K+1)
theorem level_of_lift {K : ℕ} (hk : 2147483648 ≤ K) (m : ℕ) :
    lower3 K ≤ ((KpMod 3 m).card:ℝ)/(3:ℝ)^m := by
  let M := m+K
  have e := telescope hk (by unfold M;omega : K ≤ M)
  have cc : ((support M).card:ℝ) ≤ (KpMod 3 (M+1)).card := by
    exact_mod_cast support_card (by unfold M;omega : 2 ≤ M)
  have hh := e.trans (mul_le_mul_of_nonneg_right cc (by positivity))
  refine le_trans ?_ (KpMod_density_antitone (p:=3) (by unfold M;omega : m ≤ M+1))
  unfold lower3
  rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_ofNat,pow_succ (3:ℝ) M,pow_succ (3:ℝ) K]
  linarith only [hh]

theorem cover_of_lift : lower3 2147483648 ≤ Erdos404.Eleven.outerMass 3 := by
  rw [Erdos404.Eleven.outer_eq]
  exact le_ciInf (level_of_lift le_rfl)

open Classical in
theorem integer_of_lift {K Y : ℕ} (hk : 2147483648 ≤ K) (hy : 1 ≤ Y) :
    lower3 K / 2 ≤ (((Icc 1 Y).filter fun a =>
      HasFactSumDiv 3 a (padicValNat 3 a.factorial + Nat.log 3 Y)).card : ℝ) / Y := by
  by_contra! he
  let T := (((Icc 1 Y).filter fun a =>
      HasFactSumDiv 3 a (padicValNat 3 a.factorial + Nat.log 3 Y)).card : ℝ) / Y
  change T < lower3 K / 2 at he
  have ht : 0 ≤ T := by unfold T;positivity
  have l := Erdos404.Eleven.periods (p:=3) (c:=T+lower3 K/2)
    (by linarith) (fun m => lt_of_lt_of_le (by linarith) (level_of_lift hk m)) hy
  change (T+lower3 K/2)/2 < T at l
  linarith
theorem level3 (m : ℕ) :
    lower3 2147483648 ≤ ((KpMod 3 m).card:ℝ)/(3:ℝ)^m :=
  level_of_lift le_rfl m

theorem positive3 : 0 < Erdos404.Eleven.mass 3 := by
  have h : lower3 2147483648 ≤ Erdos404.Eleven.mass 3 := le_ciInf level3
  exact lt_of_lt_of_le (by unfold lower3; positivity) h

theorem cover3 : lower3 2147483648 ≤ Erdos404.Eleven.outerMass 3 :=
  cover_of_lift

open Classical in
theorem integer3 {Y : ℕ} (hy : 1 ≤ Y) :
    lower3 2147483648 / 2 ≤ (((Icc 1 Y).filter fun a =>
      HasFactSumDiv 3 a (padicValNat 3 a.factorial + Nat.log 3 Y)).card : ℝ) / Y :=
  integer_of_lift le_rfl hy
end
end Erdos404.Three
#print axioms Erdos404.Three.telescope
#print axioms Erdos404.Three.level_of_lift
#print axioms Erdos404.Three.cover_of_lift
#print axioms Erdos404.Three.integer_of_lift
